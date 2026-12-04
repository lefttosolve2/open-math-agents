import OMAStatements.S_mo_171643
import Mathlib

namespace OMA.X_mo_171643
open OMA.S_mo_171643

lemma len_filter_flatMap {α β : Type*} (P : β → Bool) (g : α → List β) :
    ∀ L : List α, ((L.flatMap g).filter P).length = (L.map (fun d => ((g d).filter P).length)).sum
  | [] => by simp
  | d :: L => by
    rw [List.flatMap_cons, List.filter_append, List.length_append, len_filter_flatMap P g L,
      List.map_cons, List.sum_cons]

lemma count_eq (rule : TurnRule) : ∀ (runs : List ℕ) (p : SnakePoint) (seen : List SnakePoint)
    (past : List SnakeDir), seen.Nodup →
    latticeCount rule p seen past runs =
      ((directionWords runs.length).filter (admissibleWord rule p seen past runs)).length
  | [], p, seen, past, hs => by
    simp [latticeCount, directionWords, admissibleWord, permitted, latticeTrace, hs]
  | k :: ks, p, seen, past, hs => by
    rw [latticeCount, List.length_cons, directionWords, len_filter_flatMap]
    congr 1
    refine List.map_congr_left (fun d _ => ?_)
    rw [List.filter_map, List.length_map]
    by_cases hc : (rule past d && decide ((seen ++ segmentCells p d k).Nodup)) = true
    · rw [if_pos hc]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      rw [count_eq rule ks (advance p d k) (seen ++ segmentCells p d k) (d :: past) hc.2]
      congr 1
      apply List.filter_congr
      intro ds _
      simp only [Function.comp_apply, admissibleWord, permitted, latticeTrace, hc.1,
        Bool.true_and]
      congr 1
      exact Bool.decide_congr (by rw [List.append_assoc])
    · rw [if_neg hc]
      symm
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro ds _
      simp only [Function.comp_apply, admissibleWord, permitted, latticeTrace, Bool.and_eq_true,
        decide_eq_true_eq, not_and]
      intro hr hnd
      apply hc
      have hnd' : (seen ++ segmentCells p d k ++ latticeTrace (advance p d k) ks ds).Nodup := by
        have := of_decide_eq_true hnd
        rwa [List.append_assoc]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hr.1, hnd'.sublist (List.sublist_append_left _ _)⟩

lemma directionWords_nodup : ∀ n, (directionWords n).Nodup
  | 0 => by simp [directionWords]
  | n + 1 => by
    rw [directionWords, List.nodup_flatMap]
    refine ⟨fun d _ => (directionWords_nodup n).map (fun _ _ h => List.cons_injective h), ?_⟩
    refine (List.nodup_finRange 6).imp (fun {d e} hde => ?_)
    simp only [Function.onFun]
    rw [List.disjoint_left]
    intro w hw hw'
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hw
    obtain ⟨y, _, hy⟩ := List.mem_map.mp hw'
    exact hde (List.cons_eq_cons.mp hy).1.symm

theorem part1 : ∀ runs : List ℕ, (∀ k ∈ runs, 0 < k) →
    rootedLatticeCount normalizedTurn runs =
      (((directionWords runs.length).filter (admissibleWord normalizedTurn 0 [0] [] runs)).toFinset).card := by
  intro runs _
  rw [List.toFinset_card_of_nodup ((directionWords_nodup _).filter _)]
  exact count_eq _ runs 0 [0] [] (List.nodup_singleton _)


lemma optBy_mem {α : Type*} [DecidableEq α] (choices : Finset α) (cost : α → ℕ) (maximize : Bool)
    (r : α) : r ∈ optBy choices cost maximize ↔ r ∈ choices ∧
      ∀ s ∈ choices, (if maximize then cost s ≤ cost r else cost r ≤ cost s) := by
  unfold optBy
  dsimp only
  by_cases hne : (choices.image cost).Nonempty
  · rw [dif_pos hne, Finset.mem_filter]
    have hr' : r ∈ choices → cost r ∈ choices.image cost := fun hr => Finset.mem_image_of_mem _ hr
    cases maximize
    · simp only [Bool.false_eq_true, if_false]
      constructor
      · rintro ⟨hr, hc⟩
        refine ⟨hr, fun s hs => ?_⟩
        rw [hc]; exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hs)
      · rintro ⟨hr, hc⟩
        refine ⟨hr, le_antisymm ?_ (Finset.min'_le _ _ (hr' hr))⟩
        obtain ⟨t, ht, hteq⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne)
        rw [← hteq]; exact hc t ht
    · simp only [if_true]
      constructor
      · rintro ⟨hr, hc⟩
        refine ⟨hr, fun s hs => ?_⟩
        rw [hc]; exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hs)
      · rintro ⟨hr, hc⟩
        refine ⟨hr, le_antisymm (Finset.le_max' _ _ (hr' hr)) ?_⟩
        obtain ⟨t, ht, hteq⟩ := Finset.mem_image.mp (Finset.max'_mem _ hne)
        rw [← hteq]; exact hc t ht
  · rw [dif_neg hne]
    constructor
    · intro h; exact absurd h (Finset.notMem_empty _)
    · rintro ⟨hr, -⟩
      exact absurd ⟨_, Finset.mem_image_of_mem _ hr⟩ hne

lemma mem_cubeDFS : ∀ (n : ℕ) (p : SnakePoint) (seen : Finset SnakePoint) (w : List SnakeDir),
    w ∈ cubeDFS p seen n ↔ w.length = n ∧ cubeWalk p seen w
  | 0, p, seen, w => by
    cases w with
    | nil => simp only [cubeDFS, Finset.mem_singleton, List.length_nil, cubeWalk, and_self]
    | cons d w => simp only [cubeDFS, Finset.mem_singleton, reduceCtorEq, List.length_cons,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, false_and]
  | n + 1, p, seen, w => by
    rw [cubeDFS, Finset.mem_biUnion]
    constructor
    · rintro ⟨d, _, hd⟩
      dsimp only at hd
      split_ifs at hd with hc
      · obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hd
        rw [mem_cubeDFS n] at hw'
        exact ⟨by rw [List.length_cons, hw'.1], hc.1, hc.2, hw'.2⟩
      · exact absurd hd (Finset.notMem_empty _)
    · intro ⟨hl, hw⟩
      cases w with
      | nil => exact absurd hl (by rw [List.length_nil]; omega)
      | cons d w' =>
        refine ⟨d, Finset.mem_univ _, ?_⟩
        obtain ⟨h1, h2, h3⟩ := hw
        dsimp only
        rw [if_pos ⟨h1, h2⟩]
        exact Finset.mem_image.mpr ⟨w', (mem_cubeDFS n _ _ w').mpr
          ⟨by rw [List.length_cons] at hl; omega, h3⟩, rfl⟩

lemma mem_cubeSignatures (r : List ℕ) : r ∈ cubeSignatures ↔ physicalSignature r := by
  unfold cubeSignatures physicalSignature
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨s, -, hs⟩
    obtain ⟨w, hw, hwr⟩ := Finset.mem_image.mp hs
    have hw' := (mem_cubeDFS 26 (cubeStart s) {cubeStart s} w).mp hw
    exact ⟨s, w, hw'.1, hw'.2, hwr⟩
  · rintro ⟨s, w, hl, hw, hwr⟩
    exact ⟨s, Finset.mem_univ _, Finset.mem_image.mpr
      ⟨w, (mem_cubeDFS 26 (cubeStart s) {cubeStart s} w).mpr ⟨hl, hw⟩, hwr⟩⟩

theorem part4 : ∀ (r : List ℕ) (maximize : Bool), r ∈ optimalSignatures maximize ↔
    physicalSignature r ∧ ∀ s, physicalSignature s → (if maximize then signatureScore s ≤ signatureScore r
        else signatureScore r ≤ signatureScore s) := by
  intro r maximize
  unfold optimalSignatures
  rw [optBy_mem]
  generalize signatureScore = sc
  simp only [mem_cubeSignatures]


def noFive : Bool → List SnakeDir → Bool
  | _, [] => true
  | flag, d :: ds => (d != 5 || flag) && noFive (flag || snakeAxis d == 2) ds

lemma noFive_true : ∀ ds, noFive true ds = true
  | [] => rfl
  | d :: ds => by simp [noFive, noFive_true ds]

lemma axis_five : snakeAxis 5 = 2 := rfl

lemma noFive_false_iff : ∀ ds : List SnakeDir,
    noFive false ds = true ↔ ds.find? (fun d => snakeAxis d == 2) ≠ some 5
  | [] => by simp [noFive]
  | d :: ds => by
    rw [List.find?_cons]
    by_cases hd : snakeAxis d = 2
    · have : (snakeAxis d == 2) = true := by simp [hd]
      rw [this]
      simp [noFive, hd, noFive_true]
    · have : (snakeAxis d == 2) = false := by simp [hd]
      rw [this]
      have hd5 : d ≠ 5 := by rintro rfl; exact hd rfl
      have h5' : (d != 5) = true := by simp [hd5]
      simp only [noFive, Bool.or_false, this, h5', Bool.true_and]
      exact noFive_false_iff ds

lemma perm_norm : ∀ (ds : List SnakeDir) (e1 e2 : SnakeDir) (rest : List SnakeDir),
    permitted normalizedTurn (e1 :: e2 :: rest) ds =
      (permitted turnAllowed (e1 :: e2 :: rest) ds &&
        noFive ((e1 :: e2 :: rest).any (fun e => snakeAxis e == 2)) ds)
  | [], _, _, _ => by simp [permitted, noFive]
  | d :: ds, e1, e2, rest => by
    have ih := perm_norm ds d e1 (e2 :: rest)
    simp only [permitted, normalizedTurn] at ih ⊢
    rw [ih]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_cons, noFive]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨⟨h1, h3⟩, h2, ?_⟩
      convert h4 using 2
      simp only [Bool.or_comm]
    · rintro ⟨⟨h1, h3⟩, h2, h4⟩
      refine ⟨⟨h1, h2⟩, h3, ?_⟩
      convert h4 using 2
      simp only [Bool.or_comm]

lemma turn_map (f : SnakeDir → SnakeDir) (hf : IsFrame f) :
    ∀ (ds past : List SnakeDir), permitted turnAllowed (past.map f) (ds.map f) =
      permitted turnAllowed past ds
  | [], _ => rfl
  | d :: ds, past => by
    simp only [List.map_cons, permitted]
    have ih := turn_map f hf ds (d :: past)
    rw [List.map_cons] at ih
    rw [ih]
    congr 1
    cases past with
    | nil => rfl
    | cons e _ =>
      simp only [List.map_cons, turnAllowed]
      exact decide_eq_decide.mpr (not_congr (hf.2 d e))

def opp (x : SnakeDir) : SnakeDir := if x.val % 2 = 0 then x + 1 else x - 1

def frm (a b : SnakeDir) (fl : Bool) (x : SnakeDir) : SnakeDir :=
  if x = a then 0 else if x = opp a then 1 else if x = b then 2 else if x = opp b then 3
  else if (decide (x.val % 2 = 0)) != fl then 4 else 5

lemma frm_frame : ∀ a b : SnakeDir, ∀ fl : Bool, snakeAxis a ≠ snakeAxis b → IsFrame (frm a b fl) := by
  unfold IsFrame snakeAxis frm opp
  decide +kernel

lemma frm_ab : ∀ a b : SnakeDir, ∀ fl : Bool, snakeAxis a ≠ snakeAxis b →
    frm a b fl a = 0 ∧ frm a b fl b = 2 := by
  unfold snakeAxis frm opp
  decide +kernel

lemma frm_axis : ∀ a b x : SnakeDir, snakeAxis (frm a b true x) = snakeAxis (frm a b false x) := by
  unfold snakeAxis frm opp
  decide +kernel

lemma frm_flip : ∀ a b x : SnakeDir, snakeAxis a ≠ snakeAxis b →
    frm a b false x = 5 → frm a b true x = 4 := by
  unfold snakeAxis frm opp
  decide +kernel

lemma find_map_ne (f : SnakeDir → SnakeDir) (ds : List SnakeDir) (g : SnakeDir → Bool)
    (hg : ∀ x, (snakeAxis (f x) == 2) = g x) :
    (ds.map f).find? (fun d => snakeAxis d == 2) = (ds.find? g).map f := by
  rw [List.find?_map]
  congr 1
  apply List.find?_congr  -- may need adjusting
  intro x _
  exact hg x

theorem part2 : ∀ (a b : SnakeDir) (ds : List SnakeDir), permitted turnAllowed [] (a::b::ds) = true →
    ∃ f, IsFrame f ∧ permitted normalizedTurn [] ((a::b::ds).map f) = true := by
  intro a b ds h
  simp only [permitted, turnAllowed, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hab, hds⟩ := h
  have hab' : snakeAxis a ≠ snakeAxis b := fun e => hab e.symm
  let g : SnakeDir → Bool := fun x => snakeAxis (frm a b false x) == 2
  let fl : Bool := match ds.find? g with
    | some c => decide (frm a b false c = 5)
    | none => false
  refine ⟨frm a b fl, frm_frame a b fl hab', ?_⟩
  obtain ⟨ha, hb⟩ := frm_ab a b fl hab'
  simp only [List.map_cons, permitted, normalizedTurn, ha, hb]
  simp only [beq_self_eq_true, Bool.true_and]
  rw [perm_norm]
  have htm := turn_map (frm a b fl) (frm_frame a b fl hab') ds [b, a]
  simp only [List.map_cons, List.map_nil, ha, hb] at htm
  rw [htm, hds, Bool.true_and]
  have hany : ([(2 : SnakeDir), 0].any fun e => snakeAxis e == 2) = false := by decide
  rw [hany, noFive_false_iff]
  have hg : ∀ x, (snakeAxis (frm a b fl x) == 2) = g x := by
    intro x
    cases fl <;> simp only [g, frm_axis]
  rw [find_map_ne _ ds g hg]
  cases hc : ds.find? g with
  | none => simp
  | some c =>
    simp only [Option.map_some, ne_eq, Option.some.injEq]
    have hfl : fl = decide (frm a b false c = 5) := by simp only [fl, hc]
    by_cases h5 : frm a b false c = 5
    · have : fl = true := by rw [hfl]; simp [h5]
      rw [this, frm_flip a b c hab' h5]
      decide
    · have : fl = false := by rw [hfl]; simp [h5]
      rw [this]
      exact h5

lemma fixes (f : SnakeDir → SnakeDir) (hf : IsFrame f) (h0 : f 0 = 0) (h2 : f 2 = 2) :
    f 1 = 1 ∧ f 3 = 3 ∧ (f 4 = 4 ∨ f 4 = 5) ∧ (f 5 = 4 ∨ f 5 = 5) ∧ f 4 ≠ f 5 ∧
      ∀ x, snakeAxis (f x) = 2 ↔ snakeAxis x = 2 := by
  have ax : ∀ x, snakeAxis x = (x.val / 2) := fun _ => rfl
  have lt : ∀ x : SnakeDir, x.val < 6 := fun x => x.isLt
  have A : ∀ i j, (f i).val / 2 = (f j).val / 2 ↔ i.val / 2 = j.val / 2 := by
    intro i j; have := hf.2 i j; simp only [ax] at this; exact this
  have I : ∀ i j, f i = f j → i = j := hf.1
  have v0 : (f 0).val = 0 := by rw [h0]; rfl
  have v2 : (f 2).val = 2 := by rw [h2]; rfl
  have e1 := (A 1 0).mpr rfl
  have e3 := (A 3 2).mpr rfl
  have n1 : f 1 ≠ f 0 := fun h => absurd (I 1 0 h) (by decide)
  have n3 : f 3 ≠ f 2 := fun h => absurd (I 3 2 h) (by decide)
  have n45 : f 4 ≠ f 5 := fun h => absurd (I 4 5 h) (by decide)
  have a40 : ¬ ((f 4).val / 2 = (f 0).val / 2) := fun h => absurd ((A 4 0).mp h) (by decide)
  have a42 : ¬ ((f 4).val / 2 = (f 2).val / 2) := fun h => absurd ((A 4 2).mp h) (by decide)
  have a50 : ¬ ((f 5).val / 2 = (f 0).val / 2) := fun h => absurd ((A 5 0).mp h) (by decide)
  have a52 : ¬ ((f 5).val / 2 = (f 2).val / 2) := fun h => absurd ((A 5 2).mp h) (by decide)
  rw [Ne, Fin.ext_iff] at n1 n3 n45
  have l1 := lt (f 1); have l3 := lt (f 3); have l4 := lt (f 4); have l5 := lt (f 5)
  refine ⟨Fin.ext (by simp; omega), Fin.ext (by simp; omega), ?_, ?_, fun h => n45 (by rw [h]), ?_⟩
  · rcases (show (f 4).val = 4 ∨ (f 4).val = 5 by omega) with h | h
    · left; exact Fin.ext (by simp [h])
    · right; exact Fin.ext (by simp [h])
  · rcases (show (f 5).val = 4 ∨ (f 5).val = 5 by omega) with h | h
    · left; exact Fin.ext (by simp [h])
    · right; exact Fin.ext (by simp [h])
  · intro x
    rw [ax, ax]
    have hx := lt x
    have lx := lt (f x)
    constructor
    · intro h
      by_contra hne
      have : x.val / 2 = 0 ∨ x.val / 2 = 1 := by omega
      rcases this with h' | h'
      · have := (A x 0).mpr (by simpa using h'); omega
      · have := (A x 2).mpr (by simpa using h'); omega
    · intro h
      have := (A x 4).mpr (by simpa using h)
      have h4 : (f 4).val / 2 = 2 := by omega
      omega

theorem part3 : ∀ (f : SnakeDir → SnakeDir), IsFrame f → ∀ (a b : SnakeDir) (ds : List SnakeDir),
      permitted normalizedTurn [] (a::b::ds) = true →
      permitted normalizedTurn [] ((a::b::ds).map f) = true → (a::b::ds).map f = a::b::ds := by
  intro f hf a b ds h1 h2
  simp only [List.map_cons, permitted, normalizedTurn, Bool.and_eq_true, beq_iff_eq] at h1 h2
  obtain ⟨ha, hb, h1⟩ := h1
  obtain ⟨hfa, hfb, h2⟩ := h2
  subst ha hb
  rw [perm_norm, Bool.and_eq_true] at h1 h2
  obtain ⟨-, n1⟩ := h1
  obtain ⟨-, n2⟩ := h2
  rw [hfa, hfb] at n2
  have hany' : ([(2 : SnakeDir), 0].any fun e => snakeAxis e == 2) = false := by decide
  rw [hany', noFive_false_iff] at n1 n2
  obtain ⟨f1, f3, f4, f5, f45, fax⟩ := fixes f hf hfa hfb
  have hg : ∀ x, (snakeAxis (f x) == 2) = (snakeAxis x == 2) := by
    intro x; rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; exact fax x
  rw [find_map_ne f ds _ hg] at n2
  rw [List.map_cons, List.map_cons, hfa, hfb]
  suffices hfix : ∀ d ∈ ds, f d = d by
    rw [(List.map_congr_left hfix).trans (List.map_id ds)]
  cases hc : ds.find? (fun d => snakeAxis d == 2) with
  | none =>
    intro d hd
    have hnd := List.find?_eq_none.mp hc d hd
    fin_cases d
    · exact hfa
    · exact f1
    · exact hfb
    · exact f3
    · exact absurd rfl hnd
    · exact absurd rfl hnd
  | some c =>
    have hc5 : c ≠ 5 := fun h => n1 (by rw [hc, h])
    have hcax := List.find?_some hc
    have hc4 : c = 4 := by
      fin_cases c <;> first | rfl | exact absurd rfl hc5 | exact absurd hcax (by decide)
    rw [hc, hc4, Option.map_some] at n2
    have hf4 : f 4 = 4 := by
      rcases f4 with h | h
      · exact h
      · exact absurd (by rw [h]) n2
    have hf5 : f 5 = 5 := by
      rcases f5 with h | h
      · exact absurd (hf4.trans h.symm) f45
      · exact h
    intro d _
    fin_cases d
    · exact hfa
    · exact f1
    · exact hfb
    · exact f3
    · exact hf4
    · exact hf5

end OMA.X_mo_171643

theorem OMA.solution : type_of% @OMA.S_mo_171643.main :=
  ⟨OMA.X_mo_171643.part1, OMA.X_mo_171643.part2, OMA.X_mo_171643.part3, OMA.X_mo_171643.part4⟩
