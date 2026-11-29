import OMAStatements.S_oeis_a364366

-- Problem: A364366
-- Upstream: formal-conjectures statements/oeis-a364366.lean:0 (declaration OMA.S_oeis_a364366.main)
-- Credit: @nijv

namespace OMA_A364366

open OMA.S_oeis_a364366 Finset
open scoped Classical

/-! ### Part 1: Walk representation and bijection with ballot-admissible strings -/

def step (p : ℤ × ℤ) : Fin 3 → ℤ × ℤ
  | ⟨0, _⟩ => (p.2, p.1 + 1)
  | ⟨1, _⟩ => (p.2 + 1, p.1 - 1)
  | ⟨2, _⟩ => (p.2 - 1, p.1)

def walkPos : List (Fin 3) → ℤ × ℤ
  | [] => (0, 0)
  | d :: l => step (walkPos l) d

def isValid : List (Fin 3) → Prop
  | [] => True
  | d :: l =>
    isValid l ∧
    0 ≤ (step (walkPos l) d).1 ∧ 0 ≤ (step (walkPos l) d).2 ∧
    ¬ (l.head? = some 0 ∧ d = 2)

def allLists : ℕ → Finset (List (Fin 3))
  | 0 => {[]}
  | n + 1 => (Finset.univ : Finset (Fin 3)).biUnion fun d => (allLists n).image (d :: ·)

lemma mem_allLists {n : ℕ} {l : List (Fin 3)} : l ∈ allLists n ↔ l.length = n := by
  induction n generalizing l with
  | zero => simp [allLists]
  | succ n ih =>
    simp only [allLists, mem_biUnion, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨d, l', hl', rfl⟩
      simp [ih.mp hl']
    · intro hlen
      cases l with
      | nil => simp at hlen
      | cons d l' => exact ⟨d, l', ih.mpr (by simpa using hlen), rfl⟩

noncomputable def validWalks (n : ℕ) : Finset (List (Fin 3)) :=
  (allLists n).filter isValid

lemma isValid_iff (l : List (Fin 3)) :
    isValid l ↔
      (∀ (j : ℕ) (h : j + 1 < l.length),
        ¬ (l[j + 1]'h = 0 ∧ l[j]'(by omega) = 2)) ∧
      (∀ q : ℕ, 1 ≤ q → q ≤ l.length →
        0 ≤ (walkPos (l.drop (l.length - q))).1 ∧
        0 ≤ (walkPos (l.drop (l.length - q))).2) := by
  induction l with
  | nil =>
    exact ⟨fun _ => ⟨fun j hj => by simp at hj, fun q hq1 hq2 => by simp at hq2; omega⟩,
      fun _ => trivial⟩
  | cons d rest ih =>
    simp only [isValid, ih, List.length_cons]
    constructor
    · rintro ⟨⟨hpair, hpos⟩, h1, h2, hhead⟩
      refine ⟨fun j hj => ?_, fun q hq1 hq2 => ?_⟩
      · cases j with
        | zero =>
          cases rest with
          | nil => simp at hj
          | cons d' rest' => simpa using hhead
        | succ j' => exact hpair j' (by omega)
      · by_cases hq : q = rest.length + 1
        · subst hq; simpa [walkPos] using ⟨h1, h2⟩
        · have hdrop : (d :: rest).drop (rest.length + 1 - q) = rest.drop (rest.length - q) := by
            rw [show rest.length + 1 - q = (rest.length - q) + 1 by omega, List.drop_succ_cons]
          rw [hdrop]; exact hpos q hq1 (by omega)
    · rintro ⟨hpair, hpos⟩
      have hpos_top := hpos (rest.length + 1) (by omega) (le_refl _)
      simp only [Nat.sub_self, List.drop_zero, walkPos] at hpos_top
      refine ⟨⟨fun j hj => hpair (j + 1) (by omega), fun q hq1 hq2 => ?_⟩,
        hpos_top.1, hpos_top.2, ?_⟩
      · have h := hpos q hq1 (by omega)
        have hdrop : (d :: rest).drop (rest.length + 1 - q) = rest.drop (rest.length - q) := by
          rw [show rest.length + 1 - q = (rest.length - q) + 1 by omega, List.drop_succ_cons]
        rwa [hdrop] at h
      · cases rest with
        | nil => simp
        | cons d' rest' => simpa using hpair 0 (by simp)

def ballotSum {n : ℕ} (S : Fin n → ℕ) (q r : ℕ) : ℤ :=
  ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => n - q ≤ j.val),
    if (n - j.val) % 2 = 1 then
      ((if r + 3 * j.val = S j then (1 : ℤ) else 0) -
       (if r + 3 * j.val + 1 = S j then (1 : ℤ) else 0))
    else
      ((if 3 * (j.val + 1) - r = S j then (1 : ℤ) else 0) -
       (if 3 * (j.val + 1) - r + 1 = S j then (1 : ℤ) else 0))

def fromWalk {n : ℕ} (l : List (Fin 3)) (hl : l.length = n) : Fin n → ℕ :=
  fun j => 3 * j.val + 1 + (l[j.val]'(hl.symm ▸ j.isLt)).val

lemma walkPos_drop_eq_ballotSum {n : ℕ} (l : List (Fin 3)) (hl : l.length = n)
    (q : ℕ) (hq : q ≤ n) :
    walkPos (l.drop (n - q)) =
      if q % 2 = 0 then (ballotSum (fromWalk l hl) q 1, ballotSum (fromWalk l hl) q 2)
      else (ballotSum (fromWalk l hl) q 2, ballotSum (fromWalk l hl) q 1) := by
  induction q with
  | zero =>
    have hdrop : l.drop n = [] := List.drop_eq_nil_of_le (by omega)
    have hfilt : (Finset.univ : Finset (Fin n)).filter (fun j => n ≤ j.val) = ∅ := by
      ext j; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]; omega
    simp [hdrop, walkPos, ballotSum, hfilt]
  | succ q ih =>
    have hidx : n - (q + 1) < l.length := by omega
    have hdrop : l.drop (n - (q + 1)) = l[n - (q + 1)]'hidx :: l.drop (n - q) := by
      rw [List.drop_eq_getElem_cons hidx, show n - (q + 1) + 1 = n - q by omega]
    rw [hdrop, walkPos, ih (by omega)]
    let j0 : Fin n := ⟨n - (q + 1), by omega⟩
    have hfilt : (Finset.univ : Finset (Fin n)).filter (fun j => n - (q + 1) ≤ j.val) =
        insert j0 ((Finset.univ : Finset (Fin n)).filter (fun j => n - q ≤ j.val)) := by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, j0]; omega
    have hj0_not : j0 ∉ (Finset.univ : Finset (Fin n)).filter (fun j => n - q ≤ j.val) := by
      simp only [mem_filter, mem_univ, true_and, j0]; omega
    have hstep_sum : ∀ r, ballotSum (fromWalk l hl) (q + 1) r =
        (if (q + 1) % 2 = 1 then
          ((if r + 3 * j0.val = 3 * j0.val + 1 + (l[n - (q + 1)]'hidx).val then (1 : ℤ) else 0) -
           (if r + 3 * j0.val + 1 = 3 * j0.val + 1 + (l[n - (q + 1)]'hidx).val then (1 : ℤ) else 0))
        else
          ((if 3 * (j0.val + 1) - r = 3 * j0.val + 1 + (l[n - (q + 1)]'hidx).val then (1 : ℤ) else 0) -
           (if 3 * (j0.val + 1) - r + 1 = 3 * j0.val + 1 + (l[n - (q + 1)]'hidx).val then (1 : ℤ) else 0))) +
        ballotSum (fromWalk l hl) q r := by
      intro r
      unfold ballotSum
      rw [hfilt, sum_insert hj0_not]
      have hnj0 : n - j0.val = q + 1 := by simp [j0]; omega
      simp only [hnj0, fromWalk, j0]
      rfl
    rw [hstep_sum 1, hstep_sum 2]
    generalize l[n - (q + 1)]'hidx = d
    rcases Nat.mod_two_eq_zero_or_one q with hq2 | hq2 <;>
      fin_cases d <;>
      simp [step, hq2, Nat.add_mod] <;>
      split_ifs <;> omega

lemma ballotCount3_eq_validWalks_card (n : ℕ) :
    ballotCount3 n = (validWalks n).card := by
  unfold ballotCount3
  have hcard : Nat.card { l : List (Fin 3) // l ∈ validWalks n } = (validWalks n).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [← hcard]
  refine Nat.card_congr ?_
  refine
    { toFun := fun ⟨S, hS⟩ =>
        ⟨List.ofFn fun j : Fin n => ⟨S j - 3 * j.val - 1, by
            have := hS.1.1 j; omega⟩, ?_⟩
      invFun := fun ⟨l, hl⟩ =>
        ⟨fromWalk l (mem_allLists.mp (mem_filter.mp hl).1), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · simp only [validWalks, mem_filter, mem_allLists, List.length_ofFn, true_and]
    rw [isValid_iff]
    simp only [List.length_ofFn]
    let lS : List (Fin 3) := List.ofFn fun j : Fin n => ⟨S j - 3 * j.val - 1, by
        have := hS.1.1 j; omega⟩
    have hlS : lS.length = n := List.length_ofFn
    have hS_eq : fromWalk lS hlS = S := by
      funext j; simp only [fromWalk, lS, List.getElem_ofFn, Fin.eta]; have := hS.1.1 j; omega
    constructor
    · intro j hj ⟨h1, h2⟩
      simp only [List.getElem_ofFn, Fin.ext_iff, Fin.val_zero, Fin.val_two] at h1 h2
      have hcon := hS.1.2 ⟨j, by omega⟩ hj
      have hb1 := hS.1.1 ⟨j, by omega⟩
      have hb2 := hS.1.1 ⟨j + 1, hj⟩
      dsimp at hcon hb1 hb2
      omega
    · intro q hq1 hq2
      have hpos := walkPos_drop_eq_ballotSum lS hlS q hq2
      rw [hS_eq] at hpos
      change 0 ≤ (walkPos (lS.drop (n - q))).1 ∧ 0 ≤ (walkPos (lS.drop (n - q))).2
      rw [hpos]
      have h1 : 0 ≤ ballotSum S q 1 := hS.2 q hq1 hq2 1 (by omega) (by omega)
      have h2 : 0 ≤ ballotSum S q 2 := hS.2 q hq1 hq2 2 (by omega) (by omega)
      split_ifs <;> exact ⟨by assumption, by assumption⟩
  · have hlen : l.length = n := mem_allLists.mp (mem_filter.mp hl).1
    have hval := (isValid_iff l).mp (mem_filter.mp hl).2
    refine ⟨⟨fun j => ?_, fun j hj => ?_⟩, fun q hq1 hq2 r hr1 hr2 => ?_⟩
    · simp only [fromWalk]; have := (l[j.val]'(hlen.symm ▸ j.isLt)).isLt; omega
    · simp only [fromWalk]
      have hp := hval.1 j.val (by omega)
      have hd1 := (l[j.val]'(hlen.symm ▸ j.isLt)).isLt
      have hd2 := (l[j.val + 1]'(hlen.symm ▸ hj)).isLt
      intro heq
      apply hp
      exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    · have hpos := walkPos_drop_eq_ballotSum l hlen q hq2
      have hqpos := hval.2 q hq1 (by omega)
      rw [hlen, hpos] at hqpos
      have hr : r = 1 ∨ r = 2 := by omega
      rcases hr with rfl | rfl <;> split_ifs at hqpos <;> first | exact hqpos.1 | exact hqpos.2
  · rintro ⟨S, hS⟩
    ext j
    simp only [fromWalk, List.getElem_ofFn, Fin.eta]
    have := hS.1.1 j; omega
  · rintro ⟨l, hl⟩
    have hlen : l.length = n := mem_allLists.mp (mem_filter.mp hl).1
    apply Subtype.ext
    refine List.ext_getElem (by rw [List.length_ofFn, hlen]) fun i hi1 hi2 => ?_
    simp only [List.getElem_ofFn, fromWalk, Fin.ext_iff]
    omega

/-! ### Part 2: 4-term recurrence for walk counts `W n u v` -/

noncomputable def validWalksAt (n : ℕ) (u v : ℤ) : Finset (List (Fin 3)) :=
  (validWalks n).filter (fun l => walkPos l = (u, v))

noncomputable def W (n : ℕ) (u v : ℤ) : ℤ :=
  ((validWalksAt n u v).card : ℤ)

lemma walkPos_sum_le (l : List (Fin 3)) :
    (walkPos l).1 + (walkPos l).2 ≤ (l.length : ℤ) := by
  induction l with
  | nil => simp [walkPos]
  | cons d rest ih =>
    simp only [walkPos, List.length_cons, Nat.cast_add, Nat.cast_one]
    fin_cases d <;> simp [step] <;> omega

lemma walkPos_nonneg {l : List (Fin 3)} (hl : isValid l) :
    0 ≤ (walkPos l).1 ∧ 0 ≤ (walkPos l).2 := by
  cases l with
  | nil => simp [walkPos]
  | cons d rest => exact ⟨hl.2.1, hl.2.2.1⟩

lemma W_eq_zero_of_outside {n : ℕ} {u v : ℤ}
    (h : u < 0 ∨ v < 0 ∨ (n : ℤ) < u ∨ (n : ℤ) < v) : W n u v = 0 := by
  unfold W
  suffices validWalksAt n u v = ∅ by simp [this]
  rw [eq_empty_iff_forall_notMem]
  intro l hl
  simp only [validWalksAt, validWalks, mem_filter, mem_allLists] at hl
  have hnn := walkPos_nonneg hl.1.2
  have hsum := walkPos_sum_le l
  rw [hl.2] at hnn hsum
  rw [hl.1.1] at hsum
  omega

lemma W_zero (u v : ℤ) : W 0 u v = if u = 0 ∧ v = 0 then 1 else 0 := by
  unfold W validWalksAt validWalks allLists
  by_cases h : u = 0 ∧ v = 0
  · rcases h with ⟨rfl, rfl⟩
    have : (filter (fun l => walkPos l = (0, 0)) (filter isValid {[]})) = {[]} := by
      ext l; simp only [mem_filter, mem_singleton]
      exact ⟨fun h => h.1.1, fun h => by subst h; exact ⟨⟨rfl, trivial⟩, rfl⟩⟩
    simp [this]
  · have : (filter (fun l => walkPos l = (u, v)) (filter isValid {[]})) = ∅ := by
      ext l; simp only [mem_filter, mem_singleton, notMem_empty, iff_false]
      rintro ⟨⟨rfl, _⟩, hp⟩; simp [walkPos] at hp; exact h ⟨hp.1.symm, hp.2.symm⟩
    simp [this, h]

lemma W_one (u v : ℤ) : W 1 u v = if u = 0 ∧ v = 1 then 1 else 0 := by
  unfold W validWalksAt validWalks
  have hall : allLists 1 = {[0], [1], [2]} := by
    ext l
    simp only [allLists, mem_biUnion, mem_univ, true_and, mem_image, mem_singleton, mem_insert]
    constructor
    · rintro ⟨d, _, rfl, rfl⟩; fin_cases d <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, [], rfl, rfl⟩
      · exact ⟨1, [], rfl, rfl⟩
      · exact ⟨2, [], rfl, rfl⟩
  rw [hall]
  have hval : filter isValid ({[0], [1], [2]} : Finset (List (Fin 3))) = {[0]} := by
    ext l
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hv⟩
      · rfl
      · simp [isValid, walkPos, step] at hv
      · simp [isValid, walkPos, step] at hv
    · rintro rfl; exact ⟨Or.inl rfl, by simp [isValid, walkPos, step]⟩
  rw [hval]
  by_cases h : u = 0 ∧ v = 1
  · rcases h with ⟨rfl, rfl⟩
    have : filter (fun l => walkPos l = (0, 1)) ({[0]} : Finset (List (Fin 3))) = {[0]} := by
      ext l; simp only [mem_filter, mem_singleton]
      exact ⟨fun h => h.1, fun h => by subst h; exact ⟨rfl, by simp [walkPos, step]⟩⟩
    simp [this]
  · have : filter (fun l => walkPos l = (u, v)) ({[0]} : Finset (List (Fin 3))) = ∅ := by
      ext l; simp only [mem_filter, mem_singleton, notMem_empty, iff_false]
      rintro ⟨rfl, hp⟩; simp [walkPos, step] at hp; exact h ⟨hp.1.symm, hp.2.symm⟩
    simp [this, h]

lemma W_rec (n : ℕ) {u v : ℤ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    W (n + 2) u v + W n u v =
      W (n + 1) (v - 1) u + W (n + 1) (v + 1) (u - 1) + W (n + 1) v (u + 1) := by
  unfold W
  norm_cast
  let S := validWalksAt (n + 2) u v
  let S0 := S.filter (fun l => l.head? = some 0)
  let S1 := S.filter (fun l => l.head? = some 1)
  let S2 := S.filter (fun l => l.head? = some 2)
  have hpart : S.card = S0.card + S1.card + S2.card := by
    have hdisj01 : Disjoint S0 S1 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by simp_all
    have hdisj012 : Disjoint (S0 ∪ S1) S2 := Finset.disjoint_left.mpr fun l hl h2 => by
      simp only [mem_union, S0, S1, S2, mem_filter] at hl h2
      rcases hl with ⟨_, h0⟩ | ⟨_, h1⟩ <;> simp_all
    have hunion : S = S0 ∪ S1 ∪ S2 := by
      ext l
      simp only [mem_union, S0, S1, S2, mem_filter]
      constructor
      · intro hl
        have hlen : l.length = n + 2 := mem_allLists.mp (mem_filter.mp (mem_filter.mp hl).1).1
        cases l with
        | nil => simp at hlen
        | cons d rest =>
          fin_cases d
          · exact Or.inl (Or.inl ⟨hl, rfl⟩)
          · exact Or.inl (Or.inr ⟨hl, rfl⟩)
          · exact Or.inr ⟨hl, rfl⟩
      · rintro ((⟨hl, _⟩ | ⟨hl, _⟩) | ⟨hl, _⟩) <;> exact hl
    rw [hunion, card_union_of_disjoint hdisj012, card_union_of_disjoint hdisj01]
  have hS0 : S0.card = (validWalksAt (n + 1) (v - 1) u).card := by
    refine Finset.card_bij (fun l _ => l.tail) ?_ ?_ ?_
    · intro l hl
      simp only [S0, S, validWalksAt, validWalks, mem_filter, mem_allLists] at hl ⊢
      cases l with
      | nil => simp at hl
      | cons d rest =>
        simp only [List.head?_cons, Option.some.injEq] at hl
        rcases hl with ⟨⟨⟨hlen, hval⟩, hpos⟩, rfl⟩
        simp only [List.tail_cons, List.length_cons, Nat.add_right_cancel_iff] at hlen ⊢
        simp only [walkPos, step, Prod.mk.injEq] at hpos
        exact ⟨⟨hlen, hval.1⟩, Prod.ext (by omega) (by omega)⟩
    · intro l1 hl1 l2 hl2 heq
      simp only [S0, mem_filter] at hl1 hl2
      cases l1 <;> cases l2 <;> simp_all
    · intro w hw
      refine ⟨0 :: w, ?_, rfl⟩
      simp only [S0, S, validWalksAt, validWalks, mem_filter, mem_allLists] at hw ⊢
      refine ⟨⟨⟨by simp [hw.1.1], ?_⟩, ?_⟩, rfl⟩
      · simp only [isValid, hw.2, step]; exact ⟨hw.1.2, by omega, by omega, by simp⟩
      · simp [walkPos, hw.2, step]
  have hS1 : S1.card = (validWalksAt (n + 1) (v + 1) (u - 1)).card := by
    refine Finset.card_bij (fun l _ => l.tail) ?_ ?_ ?_
    · intro l hl
      simp only [S1, S, validWalksAt, validWalks, mem_filter, mem_allLists] at hl ⊢
      cases l with
      | nil => simp at hl
      | cons d rest =>
        simp only [List.head?_cons, Option.some.injEq] at hl
        rcases hl with ⟨⟨⟨hlen, hval⟩, hpos⟩, rfl⟩
        simp only [List.tail_cons, List.length_cons, Nat.add_right_cancel_iff] at hlen ⊢
        simp only [walkPos, step, Prod.mk.injEq] at hpos
        exact ⟨⟨hlen, hval.1⟩, Prod.ext (by omega) (by omega)⟩
    · intro l1 hl1 l2 hl2 heq
      simp only [S1, mem_filter] at hl1 hl2
      cases l1 <;> cases l2 <;> simp_all
    · intro w hw
      refine ⟨1 :: w, ?_, rfl⟩
      simp only [S1, S, validWalksAt, validWalks, mem_filter, mem_allLists] at hw ⊢
      refine ⟨⟨⟨by simp [hw.1.1], ?_⟩, ?_⟩, rfl⟩
      · simp only [isValid, hw.2, step]; exact ⟨hw.1.2, by omega, by omega, by simp⟩
      · simp [walkPos, hw.2, step]
  let T := validWalksAt (n + 1) v (u + 1)
  have hS2 : S2.card = (T.filter (fun w => w.head? ≠ some 0)).card := by
    refine Finset.card_bij (fun l _ => l.tail) ?_ ?_ ?_
    · intro l hl
      simp only [S2, S, T, validWalksAt, validWalks, mem_filter, mem_allLists] at hl ⊢
      cases l with
      | nil => simp at hl
      | cons d rest =>
        simp only [List.head?_cons, Option.some.injEq] at hl
        rcases hl with ⟨⟨⟨hlen, hval⟩, hpos⟩, rfl⟩
        simp only [List.tail_cons, List.length_cons, Nat.add_right_cancel_iff] at hlen ⊢
        simp only [walkPos, step, Prod.mk.injEq] at hpos
        exact ⟨⟨⟨hlen, hval.1⟩, Prod.ext (by omega) (by omega)⟩, fun h0 => hval.2.2.2 ⟨h0, rfl⟩⟩
    · intro l1 hl1 l2 hl2 heq
      simp only [S2, mem_filter] at hl1 hl2
      cases l1 <;> cases l2 <;> simp_all
    · intro w hw
      refine ⟨2 :: w, ?_, rfl⟩
      simp only [S2, S, T, validWalksAt, validWalks, mem_filter, mem_allLists] at hw ⊢
      refine ⟨⟨⟨by simp [hw.1.1.1], ?_⟩, ?_⟩, rfl⟩
      · simp only [isValid, hw.1.2, step]
        exact ⟨hw.1.1.2, by omega, by omega, fun ⟨h0, _⟩ => hw.2 h0⟩
      · simp [walkPos, hw.1.2, step]
  have hT0 : (T.filter (fun w => w.head? = some 0)).card = (validWalksAt n u v).card := by
    refine Finset.card_bij (fun w _ => w.tail) ?_ ?_ ?_
    · intro w hw
      simp only [T, validWalksAt, validWalks, mem_filter, mem_allLists] at hw ⊢
      cases w with
      | nil => simp at hw
      | cons d rest =>
        simp only [List.head?_cons, Option.some.injEq] at hw
        rcases hw with ⟨⟨⟨hlen, hval⟩, hpos⟩, rfl⟩
        simp only [List.tail_cons, List.length_cons, Nat.add_right_cancel_iff] at hlen ⊢
        simp only [walkPos, step, Prod.mk.injEq] at hpos
        exact ⟨⟨hlen, hval.1⟩, Prod.ext (by omega) (by omega)⟩
    · intro w1 hw1 w2 hw2 heq
      simp only [mem_filter] at hw1 hw2
      cases w1 <;> cases w2 <;> simp_all
    · intro w hw
      refine ⟨0 :: w, ?_, rfl⟩
      simp only [T, validWalksAt, validWalks, mem_filter, mem_allLists] at hw ⊢
      refine ⟨⟨⟨by simp [hw.1.1], ?_⟩, ?_⟩, rfl⟩
      · simp only [isValid, hw.2, step]; exact ⟨hw.1.2, by omega, by omega, by simp⟩
      · simp [walkPos, hw.2, step]
  have hTsplit : (T.filter (fun w => w.head? ≠ some 0)).card +
      (T.filter (fun w => w.head? = some 0)).card = (validWalksAt (n + 1) v (u + 1)).card := by
    rw [add_comm]
    exact Finset.card_filter_add_card_filter_not (s := T) (fun w => w.head? = some 0)
  dsimp only [S] at hpart
  omega

/-! ### Part 3: Weight function `wt` and projection `D n k` -/

def wt (u v k : ℤ) : ℤ :=
  max 0 (min (min (k + 1) (u + 1)) (min (v + 1) (u + v + 1 - k)))

lemma wt_zero {u v : ℤ} (hu : 0 ≤ u) (hv : 0 ≤ v) : wt u v 0 = 1 := by
  unfold wt; omega

lemma wt_neg {u v k : ℤ} (hk : k < 0) : wt u v k = 0 := by
  unfold wt; omega

lemma wt_neg_left {u v k : ℤ} (hu : u < 0) : wt u v k = 0 := by
  unfold wt; omega

lemma wt_neg_right {u v k : ℤ} (hv : v < 0) : wt u v k = 0 := by
  unfold wt; omega

lemma wt_ramp {u v : ℤ} (hu : -1 ≤ u) (hv : -1 ≤ v) (k : ℤ) :
    wt u v k = max 0 (k + 1) - max 0 (k - u) - max 0 (k - v) + max 0 (k - u - v - 1) := by
  unfold wt; omega

lemma wt_step_id {u v k : ℤ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hk : 0 ≤ k) :
    wt u v (k - 1) + wt u v k + wt u v (k + 1) =
      wt v (u + 1) k + wt (v + 1) (u - 1) k + wt (v - 1) u k := by
  rw [wt_ramp (by omega) (by omega), wt_ramp (by omega) (by omega),
      wt_ramp (by omega) (by omega), wt_ramp (by omega) (by omega),
      wt_ramp (by omega) (by omega), wt_ramp (by omega) (by omega)]
  have e1 : k - 1 + 1 = k := by ring
  have e2 : k + 1 + 1 = k + 2 := by ring
  have e3 : k - 1 - u = k - (u + 1) := by ring
  have e4 : k + 1 - u = k - (u - 1) := by ring
  have e5 : k - 1 - v = k - (v + 1) := by ring
  have e6 : k + 1 - v = k - (v - 1) := by ring
  have e7 : k - 1 - u - v - 1 = k - v - (u + 1) - 1 := by ring
  have e8 : k - u - v - 1 = k - (v + 1) - (u - 1) - 1 := by ring
  have e9 : k + 1 - u - v - 1 = k - (v - 1) - u - 1 := by ring
  have h0 : max (0 : ℤ) k + max 0 (k + 1) + max 0 (k + 2) = 3 * max 0 (k + 1) := by omega
  rw [e7, e8, e9, e1, e2, e3, e4, e5, e6]
  linarith

noncomputable def D (n : ℕ) (k : ℤ) : ℤ :=
  ∑ u ∈ Icc (0 : ℤ) n, ∑ v ∈ Icc (0 : ℤ) n, W n u v * wt u v k

lemma D_eq_sum_of_ge {n m : ℕ} (hnm : n ≤ m) (k : ℤ) :
    D n k = ∑ u ∈ Icc (0 : ℤ) m, ∑ v ∈ Icc (0 : ℤ) m, W n u v * wt u v k := by
  unfold D
  have hsub : Icc (0 : ℤ) n ⊆ Icc (0 : ℤ) m := Icc_subset_Icc_right (by omega)
  rw [Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_subset hsub]
    intro v _ hv
    simp only [mem_Icc, not_and, not_le] at hv
    by_cases hv0 : 0 ≤ v
    · rw [W_eq_zero_of_outside (Or.inr (Or.inr (Or.inr (hv hv0)))), zero_mul]
    · rw [W_eq_zero_of_outside (Or.inr (Or.inl (by omega))), zero_mul]
  · intro u _ hu
    simp only [mem_Icc, not_and, not_le] at hu
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases hu0 : 0 ≤ u
    · rw [W_eq_zero_of_outside (Or.inr (Or.inr (Or.inl (hu hu0)))), zero_mul]
    · rw [W_eq_zero_of_outside (Or.inl (by omega)), zero_mul]

lemma D_zero_eq_card (n : ℕ) : D n 0 = ((validWalks n).card : ℤ) := by
  have hsum : D n 0 = ∑ u ∈ Icc (0 : ℤ) n, ∑ v ∈ Icc (0 : ℤ) n, W n u v := by
    unfold D
    refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
    rw [wt_zero (mem_Icc.mp hu).1 (mem_Icc.mp hv).1, mul_one]
  rw [hsum]
  unfold W
  norm_cast
  rw [← Finset.sum_product']
  rw [← Finset.card_biUnion]
  · congr 1
    ext l
    simp only [mem_biUnion, mem_product, mem_Icc, validWalksAt, mem_filter]
    constructor
    · rintro ⟨⟨u, v⟩, _, hl, _⟩; exact hl
    · intro hl
      have hlen : l.length = n := mem_allLists.mp (mem_filter.mp hl).1
      have hnn := walkPos_nonneg (mem_filter.mp hl).2
      have hs := walkPos_sum_le l
      rw [hlen] at hs
      exact ⟨walkPos l, ⟨⟨hnn.1, by omega⟩, ⟨hnn.2, by omega⟩⟩, hl, rfl⟩
  · intro p1 _ p2 _ hne
    refine Finset.disjoint_left.mpr fun l hl1 hl2 => hne ?_
    simp only [validWalksAt, mem_filter] at hl1 hl2
    have h := hl1.2.symm.trans hl2.2
    exact Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

lemma D_neg (n : ℕ) {k : ℤ} (hk : k < 0) : D n k = 0 := by
  unfold D
  exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by rw [wt_neg hk, mul_zero]

lemma D_base0 (k : ℤ) : D 0 k = if k = 0 then 1 else 0 := by
  simp [D, W_zero, wt]
  split_ifs <;> omega

lemma D_base1 (k : ℤ) : D 1 k = if k = 0 ∨ k = 1 then 1 else 0 := by
  have hIcc : Icc (0 : ℤ) 1 = {0, 1} := by decide
  simp [D, hIcc, W_one, wt]
  split_ifs <;> omega

lemma sum_shift (n : ℕ) (a b k : ℤ) (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1) :
    ∑ u ∈ Icc (0 : ℤ) (n + 2), ∑ v ∈ Icc (0 : ℤ) (n + 2),
      W (n + 1) (v + a) (u + b) * wt u v k =
    ∑ x ∈ Icc (0 : ℤ) (n + 1), ∑ y ∈ Icc (0 : ℤ) (n + 1),
      W (n + 1) x y * wt (y - b) (x - a) k := by
  rw [Finset.sum_comm]
  have hreidx :
      ∑ v ∈ Icc (0 : ℤ) (n + 2), ∑ u ∈ Icc (0 : ℤ) (n + 2),
        W (n + 1) (v + a) (u + b) * wt u v k =
      ∑ x ∈ Icc a (n + 2 + a), ∑ y ∈ Icc b (n + 2 + b),
        W (n + 1) x y * wt (y - b) (x - a) k := by
    refine Finset.sum_nbij' (fun v => v + a) (fun x => x - a) ?_ ?_ ?_ ?_ ?_
    · intro v hv; simp only [mem_Icc] at hv ⊢; omega
    · intro x hx; simp only [mem_Icc] at hx ⊢; omega
    · intro v _; omega
    · intro x _; omega
    · intro v _
      refine Finset.sum_nbij' (fun u => u + b) (fun y => y - b) ?_ ?_ ?_ ?_ ?_
      · intro u hu; simp only [mem_Icc] at hu ⊢; omega
      · intro y hy; simp only [mem_Icc] at hy ⊢; omega
      · intro u _; omega
      · intro y _; omega
      · intro u _; simp
  rw [hreidx]
  have hbig1 :
      ∑ x ∈ Icc a (n + 2 + a), ∑ y ∈ Icc b (n + 2 + b),
        W (n + 1) x y * wt (y - b) (x - a) k =
      ∑ x ∈ Icc (-1 : ℤ) (n + 3), ∑ y ∈ Icc (-1 : ℤ) (n + 3),
        W (n + 1) x y * wt (y - b) (x - a) k := by
    have hsx : Icc a (n + 2 + a) ⊆ Icc (-1 : ℤ) (n + 3) :=
      Icc_subset_Icc (by omega) (by omega)
    have hsy : Icc b (n + 2 + b) ⊆ Icc (-1 : ℤ) (n + 3) :=
      Icc_subset_Icc (by omega) (by omega)
    rw [Finset.sum_subset hsx]
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_subset hsy]
      intro y _ hy
      simp only [mem_Icc, not_and, not_le] at hy
      by_cases hyb : b ≤ y
      · have hgt : ((n + 1 : ℕ) : ℤ) < y := by push_cast; have := hy hyb; omega
        rw [W_eq_zero_of_outside (Or.inr (Or.inr (Or.inr hgt))), zero_mul]
      · rw [wt_neg_left (by omega), mul_zero]
    · intro x _ hx
      simp only [mem_Icc, not_and, not_le] at hx
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hxa : a ≤ x
      · have hgt : ((n + 1 : ℕ) : ℤ) < x := by push_cast; have := hx hxa; omega
        rw [W_eq_zero_of_outside (Or.inr (Or.inr (Or.inl hgt))), zero_mul]
      · rw [wt_neg_right (by omega), mul_zero]
  have hbig2 :
      ∑ x ∈ Icc (0 : ℤ) (n + 1), ∑ y ∈ Icc (0 : ℤ) (n + 1),
        W (n + 1) x y * wt (y - b) (x - a) k =
      ∑ x ∈ Icc (-1 : ℤ) (n + 3), ∑ y ∈ Icc (-1 : ℤ) (n + 3),
        W (n + 1) x y * wt (y - b) (x - a) k := by
    have hs : Icc (0 : ℤ) (n + 1) ⊆ Icc (-1 : ℤ) (n + 3) :=
      Icc_subset_Icc (by omega) (by omega)
    rw [Finset.sum_subset hs]
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_subset hs]
      intro y _ hy
      simp only [mem_Icc, not_and, not_le] at hy
      by_cases hy0 : 0 ≤ y
      · have hgt : ((n + 1 : ℕ) : ℤ) < y := by push_cast; exact hy hy0
        rw [W_eq_zero_of_outside (Or.inr (Or.inr (Or.inr hgt))), zero_mul]
      · rw [W_eq_zero_of_outside (Or.inr (Or.inl (by omega))), zero_mul]
    · intro x _ hx
      simp only [mem_Icc, not_and, not_le] at hx
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hx0 : 0 ≤ x
      · have hgt : ((n + 1 : ℕ) : ℤ) < x := by push_cast; exact hx hx0
        rw [W_eq_zero_of_outside (Or.inr (Or.inr (Or.inl hgt))), zero_mul]
      · rw [W_eq_zero_of_outside (Or.inl (by omega)), zero_mul]
  rw [hbig1, ← hbig2]

lemma D_rec (n : ℕ) {k : ℤ} (hk : 0 ≤ k) :
    D (n + 2) k + D n k = D (n + 1) (k - 1) + D (n + 1) k + D (n + 1) (k + 1) := by
  have hL : D (n + 2) k + D n k =
      ∑ u ∈ Icc (0 : ℤ) (n + 2), ∑ v ∈ Icc (0 : ℤ) (n + 2),
        (W (n + 1) (v - 1) u + W (n + 1) (v + 1) (u - 1) + W (n + 1) v (u + 1)) * wt u v k := by
    rw [D_eq_sum_of_ge (by omega : n ≤ n + 2)]
    unfold D
    push_cast
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [← add_mul, W_rec n (mem_Icc.mp hu).1 (mem_Icc.mp hv).1]
  rw [hL]
  simp only [add_mul, Finset.sum_add_distrib]
  have h1 := sum_shift n (-1) 0 k (by omega) (by omega)
  have h2 := sum_shift n 1 (-1) k (by omega) (by omega)
  have h3 := sum_shift n 0 1 k (by omega) (by omega)
  simp only [add_zero, sub_zero, sub_neg_eq_add, ← sub_eq_add_neg] at h1 h2 h3
  rw [h1, h2, h3]
  unfold D
  push_cast
  simp only [← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
  congr 1
  exact (wt_step_id (mem_Icc.mp hx).1 (mem_Icc.mp hy).1 hk).symm

/-! ### Part 4: Convolution `C n k` and equality `D n k = Cz n k` -/

def C : ℕ → ℕ → ℕ
  | n, 0 => a004148 n
  | n, k + 1 => ∑ j ∈ range n, a004148 j * C (n - 1 - j) k

lemma a004148_zero : a004148 0 = 1 := by simp [a004148]
lemma a004148_one : a004148 1 = 1 := by simp [a004148]

lemma a004148_rec_range (m : ℕ) :
    a004148 (m + 2) + a004148 m =
      a004148 (m + 1) + ∑ j ∈ range (m + 1), a004148 j * a004148 (m - j) := by
  have hdef : a004148 (m + 2) =
      a004148 (m + 1) + ∑ k ∈ Icc 1 m, a004148 k * a004148 (m - k) := by
    rw [a004148]
    simp only [Nat.add_sub_cancel]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    simp [(mem_Icc.mp hk).2]
  have hrange : ∑ j ∈ range (m + 1), a004148 j * a004148 (m - j) =
      a004148 m + ∑ k ∈ Icc 1 m, a004148 k * a004148 (m - k) := by
    rw [Finset.sum_range_succ']
    simp only [a004148_zero, one_mul, Nat.sub_zero, add_comm]
    congr 1
    refine Finset.sum_nbij' (fun j => j + 1) (fun k => k - 1) ?_ ?_ ?_ ?_ ?_
    · intro j hj; simp only [mem_range] at hj; simp only [mem_Icc]; omega
    · intro k hk; simp only [mem_Icc] at hk; simp only [mem_range]; omega
    · intro j _; omega
    · intro k hk; simp only [mem_Icc] at hk; omega
    · intro j _; simp
  omega

lemma C_zero_succ (k : ℕ) : C 0 (k + 1) = 0 := by simp [C]

lemma C_rec_zero (n : ℕ) :
    C (n + 2) 0 + C n 0 = C (n + 1) 0 + C (n + 1) 1 := by
  simp only [C, Nat.add_sub_cancel]
  exact a004148_rec_range n

lemma C_rec_succ (n k : ℕ) :
    C (n + 2) (k + 1) + C n (k + 1) =
      C (n + 1) k + C (n + 1) (k + 1) + C (n + 1) (k + 2) := by
  have hL : C (n + 2) (k + 1) =
      C (n + 1) k + C n k + ∑ m ∈ range n, a004148 (m + 2) * C (n - 1 - m) k := by
    simp only [C]
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have h1 : n + 2 - 1 = n + 1 := by omega
    have h2 : n + 1 - 1 = n := by omega
    simp only [h1, zero_add, h2, a004148_zero, a004148_one, one_mul, Nat.sub_zero]
    have hsum : ∑ m ∈ range n, a004148 (m + 1 + 1) * C (n + 1 - (m + 1 + 1)) k =
        ∑ m ∈ range n, a004148 (m + 2) * C (n - 1 - m) k :=
      Finset.sum_congr rfl fun m _ => by congr 2; omega
    rw [hsum]
    ring
  have hM : C (n + 1) (k + 1) =
      C n k + ∑ m ∈ range n, a004148 (m + 1) * C (n - 1 - m) k := by
    simp only [C]
    rw [Finset.sum_range_succ']
    simp only [a004148_zero, one_mul, Nat.sub_zero, Nat.add_sub_cancel]
    have hsum : ∑ m ∈ range n, a004148 (m + 1) * C (n - (m + 1)) k =
        ∑ m ∈ range n, a004148 (m + 1) * C (n - 1 - m) k :=
      Finset.sum_congr rfl fun m _ => by congr 2; omega
    rw [hsum, add_comm]
  have hR : C (n + 1) (k + 2) =
      ∑ m ∈ range n, (∑ i ∈ range (m + 1), a004148 i * a004148 (m - i)) * C (n - 1 - m) k := by
    have h1 : C (n + 1) (k + 2) = ∑ i ∈ range n, a004148 i * C (n - i) (k + 1) := by
      simp only [C]
      rw [Finset.sum_range_succ]
      simp
    rw [h1]
    simp only [C, Finset.mul_sum, Finset.sum_mul, Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun p : Σ _ : ℕ, ℕ => (⟨p.1 + p.2, p.1⟩ : Σ _ : ℕ, ℕ))
      (fun q : Σ _ : ℕ, ℕ => (⟨q.2, q.1 - q.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_sigma, mem_range] at hp ⊢
      omega
    · intro q hq
      simp only [mem_sigma, mem_range] at hq ⊢
      omega
    · intro p hp
      simp only [mem_sigma, mem_range] at hp
      ext <;> simp
    · intro q hq
      simp only [mem_sigma, mem_range] at hq
      ext
      · dsimp; omega
      · rfl
    · intro p hp
      simp only [mem_sigma, mem_range] at hp
      have hsub : n - p.1 - 1 - p.2 = n - 1 - (p.1 + p.2) := by omega
      simp only [Nat.add_sub_cancel_left, hsub]
      ring
  have hC : C n (k + 1) = ∑ m ∈ range n, a004148 m * C (n - 1 - m) k := rfl
  rw [hL, hC, hM, hR]
  have hcomb :
      (∑ m ∈ range n, a004148 (m + 2) * C (n - 1 - m) k) +
      (∑ m ∈ range n, a004148 m * C (n - 1 - m) k) =
      (∑ m ∈ range n, a004148 (m + 1) * C (n - 1 - m) k) +
      (∑ m ∈ range n, (∑ i ∈ range (m + 1), a004148 i * a004148 (m - i)) * C (n - 1 - m) k) := by
    simp only [← Finset.sum_add_distrib, ← add_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [a004148_rec_range m]
  omega

def Cz (n : ℕ) (k : ℤ) : ℤ :=
  if 0 ≤ k then (C n k.toNat : ℤ) else 0

lemma Cz_base0 (k : ℤ) : Cz 0 k = if k = 0 then 1 else 0 := by
  unfold Cz
  by_cases hk : 0 ≤ k
  · simp only [hk, ite_true]
    by_cases hk0 : k = 0
    · subst hk0; simp [C, a004148_zero]
    · have hpos : 0 < k.toNat := by omega
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k.toNat ≠ 0)
      simp [hm, C_zero_succ, hk0]
  · simp [hk, show k ≠ 0 by omega]

lemma Cz_base1 (k : ℤ) : Cz 1 k = if k = 0 ∨ k = 1 then 1 else 0 := by
  unfold Cz
  by_cases hk : 0 ≤ k
  · simp only [hk, ite_true]
    by_cases hk0 : k = 0
    · subst hk0; simp [C, a004148_one]
    · by_cases hk1 : k = 1
      · subst hk1; simp [C, a004148_zero]
      · have hge2 : 2 ≤ k.toNat := by omega
        obtain ⟨m, hm⟩ : ∃ m, k.toNat = m + 2 := ⟨k.toNat - 2, by omega⟩
        simp [hm, C, hk0, hk1]
  · simp [hk, show ¬ (k = 0 ∨ k = 1) by omega]

lemma Cz_rec (n : ℕ) {k : ℤ} (hk : 0 ≤ k) :
    Cz (n + 2) k + Cz n k = Cz (n + 1) (k - 1) + Cz (n + 1) k + Cz (n + 1) (k + 1) := by
  unfold Cz
  by_cases hk0 : k = 0
  · subst hk0
    simp only [le_refl, ite_true, show ¬ (0 : ℤ) ≤ 0 - 1 by omega, ite_false,
      Int.toNat_zero, zero_add, Int.toNat_one]
    exact_mod_cast C_rec_zero n
  · have hk1 : 0 ≤ k - 1 := by omega
    have hk2 : 0 ≤ k + 1 := by omega
    simp only [hk, hk1, hk2, ite_true]
    obtain ⟨m, hm⟩ : ∃ m : ℕ, k.toNat = m + 1 := ⟨k.toNat - 1, by omega⟩
    have hm1 : (k - 1).toNat = m := by omega
    have hm2 : (k + 1).toNat = m + 2 := by omega
    rw [hm, hm1, hm2]
    exact_mod_cast C_rec_succ n m

lemma D_eq_Cz (n : ℕ) (k : ℤ) : D n k = Cz n k := by
  induction n using Nat.twoStepInduction generalizing k with
  | zero => rw [D_base0, Cz_base0]
  | one => rw [D_base1, Cz_base1]
  | more n ih0 ih1 =>
    by_cases hk : 0 ≤ k
    · have hD := D_rec n hk
      have hC := Cz_rec n hk
      rw [ih0 k, ih1 (k - 1), ih1 k, ih1 (k + 1)] at hD
      omega
    · rw [D_neg _ (by omega)]
      simp [Cz, hk]

end OMA_A364366

theorem OMA.solution : type_of% @OMA.S_oeis_a364366.main := by
  intro n
  have h1 := OMA_A364366.ballotCount3_eq_validWalks_card n
  have h2 := OMA_A364366.D_zero_eq_card n
  have h3 := OMA_A364366.D_eq_Cz n 0
  simp only [OMA_A364366.Cz, le_refl, ite_true, Int.toNat_zero, OMA_A364366.C] at h3
  omega
