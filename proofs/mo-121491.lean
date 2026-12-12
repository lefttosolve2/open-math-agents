import OMAStatements.S_mo_121491
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.Perm.Basic

-- Crux
-- ∀ (Q : Type) (oQ : OrdDivGrp Q) (g : Nat) (c : Q) (u v : Fin g → Q),
--   (∀ q : Q, finCount oQ (pairedSlopes oQ u c) q =
--     finCount oQ (pairedSlopes oQ v c) q) →
--   ∃ s : Fin g → Bool, ∀ q : Q,
--     finCount oQ (signFlip oQ s c u) q = finCount oQ v q
-- Mapping the paired lists to the smaller slope in each reflection pair
-- counts each representative twice. Matching equal representatives then
-- gives a choice of reflection at every index.

namespace OMA

open S_mo_121491

private abbrev slopeGroup {Q : Type} (oQ : OrdDivGrp Q) : AddCommGroup Q :=
  letI : Add Q := ⟨oQ.add⟩
  letI : Zero Q := ⟨oQ.zero⟩
  letI : Neg Q := ⟨oQ.neg⟩
  { AddGroup.ofLeftAxioms oQ.add_assoc oQ.zero_add
      (fun a => (oQ.add_comm _ _).trans (oQ.add_neg a)) with
    add_comm := oQ.add_comm }

private theorem add_reflect {Q : Type} (oQ : OrdDivGrp Q) (c x : Q) :
    oQ.add x (sub oQ c x) = c := by
  letI := slopeGroup oQ
  change x + (c + -x) = c
  rw [add_comm c (-x), ← add_assoc, add_neg_cancel, zero_add]

private theorem reflect_involutive {Q : Type} (oQ : OrdDivGrp Q) (c : Q) :
    Function.Involutive (sub oQ c) := by
  intro x
  have h := (add_reflect oQ c (sub oQ c x)).trans
    ((oQ.add_comm _ _).trans (add_reflect oQ c x)).symm
  letI := slopeGroup oQ
  exact add_left_cancel h

private theorem reflect_fixed {Q : Type} (oQ : OrdDivGrp Q) (c x : Q) :
    sub oQ c x = x ↔ oQ.add x x = c := by
  constructor
  · intro h
    simpa only [h] using add_reflect oQ c x
  · intro h
    letI := slopeGroup oQ
    exact add_left_cancel ((add_reflect oQ c x).trans h.symm)

private def representative {Q : Type} (oQ : OrdDivGrp Q) (c x : Q) : Q :=
  @ite Q (oQ.le x (sub oQ c x)) (oQ.decLe _ _) x (sub oQ c x)

private theorem representative_cases {Q : Type} (oQ : OrdDivGrp Q) (c x : Q) :
    representative oQ c x = x ∨ representative oQ c x = sub oQ c x := by
  unfold representative
  split <;> simp

private theorem representative_reflect {Q : Type} (oQ : OrdDivGrp Q) (c x : Q) :
    representative oQ c (sub oQ c x) = representative oQ c x := by
  unfold representative
  rw [reflect_involutive oQ c x]
  split <;> split
  · exact oQ.le_antisymm _ _ ‹_› ‹_›
  · rfl
  · rfl
  · exact ((oQ.le_total x (sub oQ c x)).elim ‹¬ oQ.le x _› ‹¬ oQ.le _ x›).elim

private theorem eq_or_reflect_of_representative {Q : Type} (oQ : OrdDivGrp Q)
    {c x y : Q} (h : representative oQ c x = representative oQ c y) :
    y = x ∨ y = sub oQ c x := by
  rcases representative_cases oQ c x with hx | hx <;>
    rcases representative_cases oQ c y with hy | hy <;> rw [hx, hy] at h
  · exact Or.inl h.symm
  · exact Or.inr ((reflect_involutive oQ c y).symm.trans
      (congrArg (sub oQ c) h.symm))
  · exact Or.inr h.symm
  · exact Or.inl ((reflect_involutive oQ c y).symm.trans
      ((congrArg (sub oQ c) h.symm).trans (reflect_involutive oQ c x)))

private theorem count_ofFn {Q : Type} [DecidableEq Q] (oQ : OrdDivGrp Q)
    {n : Nat} (u : Fin n → Q) (q : Q) :
    (List.ofFn u).count q = finCount oQ u q := by
  induction n with
  | zero => simp [finCount]
  | succ n ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.count_append, finCount, ih]
    by_cases h : u (Fin.last n) = q <;> simp [h]

private theorem same_iff_perm {Q : Type} (oQ : OrdDivGrp Q)
    {n : Nat} (u v : Fin n → Q) :
    SameMultiset oQ u v ↔ (List.ofFn u).Perm (List.ofFn v) := by
  letI := oQ.decEq
  rw [List.perm_iff_count]
  simp only [count_ofFn oQ, SameMultiset]

private theorem paired_list {Q : Type} (oQ : OrdDivGrp Q)
    {g : Nat} (u : Fin g → Q) (c : Q) :
    List.ofFn (pairedSlopes oQ u c) =
      List.ofFn u ++ (List.ofFn u).map (sub oQ c) := by
  rw [List.ofFn_add, List.map_ofFn]
  congr 1
  · apply congrArg List.ofFn
    funext i
    simp [pairedSlopes, i.isLt]
  · apply congrArg List.ofFn
    funext i
    have hn : ¬ g + i.val < g := by omega
    simp [pairedSlopes, Fin.natAdd, hn]

private theorem paired_count {Q : Type} (oQ : OrdDivGrp Q)
    {g : Nat} (u : Fin g → Q) (c q : Q) :
    finCount oQ (pairedSlopes oQ u c) q =
      finCount oQ u q + finCount oQ (fun i => sub oQ c (u i)) q := by
  letI := oQ.decEq
  rw [← count_ofFn, paired_list, List.count_append, List.map_ofFn]
  simp only [count_ofFn oQ, Function.comp_def]

private theorem perm_lift_map {α β : Type} [DecidableEq α] (f : α → β)
    {l : List β} {v : List α} (h : l.Perm (v.map f)) :
    ∃ w : List α, w.Perm v ∧ w.map f = l := by
  induction l generalizing v with
  | nil =>
    have hv : v = [] := by simpa using h.length_eq.symm
    subst v
    exact ⟨[], List.Perm.nil, rfl⟩
  | cons a l ih =>
    have ha : a ∈ v.map f := h.mem_iff.mp (by simp)
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    have hp := List.perm_cons_erase hb
    have ht : l.Perm ((v.erase b).map f) :=
      (h.trans (hp.map f)).cons_inv
    obtain ⟨w, hw, hm⟩ := ih ht
    exact ⟨b :: w, (hw.cons b).trans hp.symm, by simp [hm]⟩

private theorem paired_representatives {Q : Type} (oQ : OrdDivGrp Q)
    {g : Nat} (u : Fin g → Q) (c : Q) :
    (List.ofFn (pairedSlopes oQ u c)).map (representative oQ c) =
      (List.ofFn u).map (representative oQ c) ++
        (List.ofFn u).map (representative oQ c) := by
  simp [paired_list, List.map_map, Function.comp_def, representative_reflect]

private theorem signs_of_paired {Q : Type} (oQ : OrdDivGrp Q)
    {g : Nat} {u v : Fin g → Q} {c : Q}
    (h : SameMultiset oQ (pairedSlopes oQ u c) (pairedSlopes oQ v c)) :
    ∃ s : Fin g → Bool, SameMultiset oQ (signFlip oQ s c u) v := by
  letI := oQ.decEq
  have hp := ((same_iff_perm oQ _ _).mp h).map (representative oQ c)
  rw [paired_representatives, paired_representatives] at hp
  have hm : ((List.ofFn u).map (representative oQ c)).Perm
      ((List.ofFn v).map (representative oQ c)) := by
    rw [List.perm_iff_count] at hp ⊢
    intro q
    specialize hp q
    simp only [List.count_append] at hp
    omega
  obtain ⟨w, hw, hmap⟩ := perm_lift_map _ hm
  have hlen : w.length = g := hw.length_eq.trans List.length_ofFn
  let v' : Fin g → Q := fun i => w.get (i.cast hlen.symm)
  have hw' : List.ofFn v' = w := by
    subst g
    exact List.ofFn_get w
  rw [← hw', List.map_ofFn, List.map_ofFn, List.ofFn_inj] at hmap
  let s : Fin g → Bool := fun i => decide (v' i ≠ u i)
  have hflip : signFlip oQ s c u = v' := by
    funext i
    have hi : representative oQ c (u i) = representative oQ c (v' i) :=
      (congrFun hmap i).symm
    by_cases he : v' i = u i
    · simp [signFlip, s, he]
    · simpa [signFlip, s, he] using
        ((eq_or_reflect_of_representative oQ hi).resolve_left he).symm
  exact ⟨s, (same_iff_perm oQ _ _).mpr (by rw [hflip, hw']; exact hw)⟩

private theorem paired_sum {Q : Type} (oQ : OrdDivGrp Q)
    {g : Nat} (u : Fin g → Q) (c : Q) :
    letI := slopeGroup oQ
    (List.ofFn (pairedSlopes oQ u c)).sum = g • c := by
  letI := slopeGroup oQ
  rw [paired_list, List.sum_append, List.map_ofFn, List.sum_ofFn, List.sum_ofFn,
    ← Finset.sum_add_distrib]
  simp only [Function.comp_def]
  have h : ∀ i : Fin g, u i + sub oQ c (u i) = c := fun i => add_reflect oQ c (u i)
  simp [h]

private theorem center_of_paired {Q : Type} (oQ : OrdDivGrp Q)
    {g : Nat} (hg : g ≥ 1) {u v : Fin g → Q} {c d : Q}
    (h : SameMultiset oQ (pairedSlopes oQ u c) (pairedSlopes oQ v d)) : c = d := by
  letI := slopeGroup oQ
  have he := ((same_iff_perm oQ _ _).mp h).sum_eq
  rw [paired_sum oQ u c, paired_sum oQ v d] at he
  have mono (a b : Q) (hab : oQ.le a b) (n : Nat) : oQ.le (n • a) (n • b) := by
    induction n with
    | zero =>
      simpa only [zero_nsmul] using (show oQ.le (0 : Q) 0 from oQ.le_refl oQ.zero)
    | succ n ih =>
      rw [succ_nsmul, succ_nsmul]
      apply oQ.le_trans _ (n • a + b) _
      · exact oQ.add_le_add_left _ _ _ hab
      · rw [add_comm (n • a) b, add_comm (n • b) b]
        exact oQ.add_le_add_left _ _ _ ih
  have eq_of_le (a b : Q) (hab : oQ.le a b) (hn : g • a = g • b) : a = b := by
    cases g with
    | zero => omega
    | succ n =>
      have hle := oQ.add_le_add_left _ _ b (mono a b hab n)
      change oQ.le (b + n • a) (b + n • b) at hle
      rw [add_comm b (n • a), add_comm b (n • b), ← succ_nsmul, ← hn, succ_nsmul] at hle
      have hcancel := oQ.add_le_add_left _ _ (-(n • a)) hle
      change oQ.le (-(n • a) + (n • a + b)) (-(n • a) + (n • a + a)) at hcancel
      exact oQ.le_antisymm _ _ hab
        (by simpa only [← add_assoc, neg_add_cancel, zero_add] using hcancel)
  exact (oQ.le_total c d).elim (fun hcd => eq_of_le c d hcd he)
    (fun hdc => (eq_of_le d c hdc he.symm).symm)

private def countIndicator {Q : Type} (oQ : OrdDivGrp Q) (x q : Q) : Nat :=
  if @decide (x = q) (oQ.decEq x q) then 1 else 0

private theorem finCount_succ {Q : Type} (oQ : OrdDivGrp Q)
    {g : Nat} (u : Fin (g + 1) → Q) (q : Q) :
    finCount oQ u q =
      finCount oQ (fun i => u i.castSucc) q + countIndicator oQ (u (Fin.last g)) q := rfl

private theorem paired_of_flip {Q : Type} (oQ : OrdDivGrp Q)
    {g : Nat} (s : Fin g → Bool) (c : Q) (u : Fin g → Q) :
    SameMultiset oQ (pairedSlopes oQ (signFlip oQ s c u) c) (pairedSlopes oQ u c) := by
  intro q
  rw [paired_count, paired_count]
  induction g with
  | zero => rfl
  | succ g ih =>
    have h := ih (fun i => s i.castSucc) (fun i => u i.castSucc)
    change finCount oQ (fun i : Fin g => signFlip oQ s c u i.castSucc) q +
      finCount oQ (fun i : Fin g => sub oQ c (signFlip oQ s c u i.castSucc)) q =
      finCount oQ (fun i : Fin g => u i.castSucc) q +
      finCount oQ (fun i : Fin g => sub oQ c (u i.castSucc)) q at h
    have hlast :
        countIndicator oQ (signFlip oQ s c u (Fin.last g)) q +
          countIndicator oQ (sub oQ c (signFlip oQ s c u (Fin.last g))) q =
        countIndicator oQ (u (Fin.last g)) q +
          countIndicator oQ (sub oQ c (u (Fin.last g))) q := by
      unfold signFlip
      by_cases hs : s (Fin.last g) = true
      · rw [if_pos hs, reflect_involutive oQ c (u (Fin.last g)), Nat.add_comm]
      · rw [if_neg hs]
    simp only [finCount_succ]
    omega

private theorem gsp_of_paired {Q : Type} (oQ : OrdDivGrp Q)
    {g : Nat} (hg : g ≥ 1) {u v : Fin g → Q} {c d : Q}
    (h : SameMultiset oQ (pairedSlopes oQ u c) (pairedSlopes oQ v d)) :
    GSpOrbitEquiv oQ u c v d := by
  have hcd := center_of_paired oQ hg h
  subst d
  exact ⟨rfl, signs_of_paired oQ h⟩

private theorem paired_congr {Q : Type} (oQ : OrdDivGrp Q)
    {g : Nat} {u v : Fin g → Q} (c : Q) (h : SameMultiset oQ u v) :
    SameMultiset oQ (pairedSlopes oQ u c) (pairedSlopes oQ v c) := by
  have hp := (same_iff_perm oQ _ _).mp h
  apply (same_iff_perm oQ _ _).mpr
  rw [paired_list, paired_list]
  exact hp.append (hp.map _)

private theorem paired_of_gsp {Q : Type} (oQ : OrdDivGrp Q)
    {g : Nat} {u v : Fin g → Q} {c d : Q}
    (h : GSpOrbitEquiv oQ u c v d) :
    SameMultiset oQ (pairedSlopes oQ u c) (pairedSlopes oQ v d) := by
  obtain ⟨rfl, s, hs⟩ := h
  intro q
  exact (paired_of_flip oQ s c u q).symm.trans (paired_congr oQ c hs q)

private theorem inert_iff {Q : Type} (oQ : OrdDivGrp Q)
    {g : Nat} (hg : g ≥ 1) {u v : Fin g → Q} {c d : Q}
    (hu : IsInertGaloisInvariant oQ u c) (hv : IsInertGaloisInvariant oQ v d) :
    SameMultiset oQ (pairedSlopes oQ u c) (pairedSlopes oQ v d) ↔
      GUOrbitEquiv oQ u c v d := by
  constructor
  · intro h
    have hcd := center_of_paired oQ hg h
    subst d
    refine ⟨rfl, fun q => ?_⟩
    have hq := h q
    rw [paired_count, paired_count, ← hu q, ← hv q] at hq
    omega
  · rintro ⟨rfl, h⟩
    exact paired_congr oQ c h

private theorem parity_ofFn {g : Nat} (s : Fin g → Bool) :
    parityBool s = (List.ofFn s).foldl xor false := by
  induction g with
  | zero => rfl
  | succ g ih =>
    rw [parityBool, List.ofFn_succ', List.concat_eq_append, List.foldl_append, ih]
    rfl

private theorem parity_xor {g : Nat} (s t : Fin g → Bool) :
    parityBool (fun i => xor (s i) (t i)) = xor (parityBool s) (parityBool t) := by
  induction g with
  | zero => rfl
  | succ g ih =>
    simp only [parityBool, ih, Bool.xor_assoc]
    rw [Bool.xor_left_comm (parityBool (fun i : Fin g => t i.castSucc)) (s (Fin.last g))]

private theorem parity_false (g : Nat) :
    parityBool (fun _ : Fin g => false) = false := by
  induction g with
  | zero => rfl
  | succ g ih => simp [parityBool, ih]

private def singleFlip {g : Nat} (i j : Fin g) : Bool :=
  decide (j = i)

private theorem parity_single {g : Nat} (i : Fin g) :
    parityBool (singleFlip i) = true := by
  induction g with
  | zero => exact i.elim0
  | succ g ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have hz : (fun j : Fin g => singleFlip (Fin.last g) j.castSucc) = fun _ => false := by
        funext j
        simp [singleFlip, Fin.castSucc_ne_last]
      simp [parityBool, hz, parity_false, singleFlip]
    · have hs (j : Fin g) : (fun k : Fin g => singleFlip j.castSucc k.castSucc) = singleFlip j := by
        funext k
        simp [singleFlip]
      rw [parityBool, hs j, ih j]
      simp [singleFlip, Ne.symm (Fin.castSucc_ne_last j)]

private theorem flip_comp {Q : Type} (oQ : OrdDivGrp Q) {g : Nat}
    (s t : Fin g → Bool) (c : Q) (u : Fin g → Q) :
    signFlip oQ s c (signFlip oQ t c u) = signFlip oQ (fun i => xor (s i) (t i)) c u := by
  funext i
  unfold signFlip
  cases hs : s i <;> cases ht : t i <;>
    simp [hs, ht, reflect_involutive oQ c (u i)]

private theorem single_flip_fixed {Q : Type} (oQ : OrdDivGrp Q) {g : Nat}
    {i : Fin g} {c : Q} {u : Fin g → Q} (h : sub oQ c (u i) = u i) :
    signFlip oQ (singleFlip i) c u = u := by
  funext j
  by_cases hj : j = i
  · subst j
    simpa [signFlip, singleFlip] using h
  · simp [signFlip, singleFlip, hj]

private theorem gso_of_fixed {Q : Type} (oQ : OrdDivGrp Q)
    {g : Nat} (hg : g ≥ 1) {u v : Fin g → Q} {c d : Q}
    (hf : ∃ i : Fin g, oQ.add (u i) (u i) = c)
    (h : SameMultiset oQ (pairedSlopes oQ u c) (pairedSlopes oQ v d)) :
    GSOOrbitEquiv oQ u c v d := by
  obtain ⟨rfl, s, hs⟩ := gsp_of_paired oQ hg h
  obtain ⟨i, hi⟩ := hf
  by_cases he : parityBool s = false
  · exact ⟨rfl, s, he, hs⟩
  · have ht : parityBool s = true := Bool.eq_true_of_not_eq_false he
    refine ⟨rfl, (fun j => xor (s j) (singleFlip i j)), ?_, ?_⟩
    · rw [parity_xor, ht, parity_single]
      rfl
    · rw [← flip_comp, single_flip_fixed oQ ((reflect_fixed oQ c (u i)).mpr hi)]
      exact hs

private def lowerSide {Q : Type} (oQ : OrdDivGrp Q) (c x : Q) : Bool :=
  @decide (oQ.le x (sub oQ c x)) (oQ.decLe _ _)

private theorem lowerSide_reflect {Q : Type} (oQ : OrdDivGrp Q) (c x : Q)
    (h : sub oQ c x ≠ x) :
    lowerSide oQ c (sub oQ c x) = !(lowerSide oQ c x) := by
  unfold lowerSide
  rw [reflect_involutive oQ c x]
  rcases oQ.le_total x (sub oQ c x) with hle | hge
  · have hn : ¬ oQ.le (sub oQ c x) x := fun hge => h (oQ.le_antisymm _ _ hge hle)
    simp [hle, hn]
  · have hn : ¬ oQ.le x (sub oQ c x) := fun hle => h (oQ.le_antisymm _ _ hge hle)
    simp [hge, hn]

private theorem lowerSide_flip {Q : Type} (oQ : OrdDivGrp Q)
    {g : Nat} (s : Fin g → Bool) (c : Q) (u : Fin g → Q)
    (h : ∀ i : Fin g, oQ.add (u i) (u i) ≠ c) :
    parityBool (fun i => lowerSide oQ c (signFlip oQ s c u i)) =
      xor (parityBool s) (parityBool (fun i => lowerSide oQ c (u i))) := by
  rw [← parity_xor]
  congr 1
  funext i
  have hi : sub oQ c (u i) ≠ u i := fun he => h i ((reflect_fixed oQ c (u i)).mp he)
  unfold signFlip
  cases s i <;> simp [lowerSide_reflect oQ c (u i) hi]

private theorem parity_congr {Q : Type} (oQ : OrdDivGrp Q)
    {g : Nat} {u v : Fin g → Q} (f : Q → Bool) (h : SameMultiset oQ u v) :
    parityBool (fun i => f (u i)) = parityBool (fun i => f (v i)) := by
  letI : RightCommutative xor := ⟨fun a b c => by
    rw [Bool.xor_assoc, Bool.xor_assoc, Bool.xor_comm b c]⟩
  rw [parity_ofFn, parity_ofFn]
  have hp := ((same_iff_perm oQ _ _).mp h).map f
  rw [List.map_ofFn, List.map_ofFn] at hp
  exact hp.foldl_eq false

private theorem gso_odd_example {Q : Type} (oQ : OrdDivGrp Q)
    {g : Nat} (hg : g ≥ 1) (u : Fin g → Q) (c : Q)
    (h : ∀ i : Fin g, oQ.add (u i) (u i) ≠ c) :
    ∃ v : Fin g → Q,
      SameMultiset oQ (pairedSlopes oQ u c) (pairedSlopes oQ v c) ∧
      ¬ GSOOrbitEquiv oQ u c v c := by
  let i : Fin g := ⟨0, hg⟩
  refine ⟨signFlip oQ (singleFlip i) c u, fun q => (paired_of_flip oQ _ c u q).symm, ?_⟩
  rintro ⟨_, s, he, hs⟩
  have hp := parity_congr oQ (lowerSide oQ c) hs
  rw [lowerSide_flip oQ s c u h, lowerSide_flip oQ (singleFlip i) c u h,
    he, parity_single, Bool.false_xor, Bool.true_xor] at hp
  cases parityBool (fun j => lowerSide oQ c (u j)) <;> simp at hp

private theorem unitary_split_two :
    SameMultiset intOrdGrp (pairedSlopes intOrdGrp unitarySplit2A 1)
      (pairedSlopes intOrdGrp unitarySplit2B 1) ∧
      ¬ GUOrbitEquiv intOrdGrp unitarySplit2A 1 unitarySplit2B 1 := by
  constructor
  · apply (same_iff_perm intOrdGrp _ _).mpr
    change ([1, 1, 0, 0] : List Int).Perm [1, 0, 0, 1]
    decide
  · intro h
    have hq := h.2 1
    change (2 : Nat) = 1 at hq
    omega

private theorem unitary_split_three :
    finSum intOrdGrp unitarySplit3A = finSum intOrdGrp unitarySplit3B ∧
      SameMultiset intOrdGrp (pairedSlopes intOrdGrp unitarySplit3A 6)
        (pairedSlopes intOrdGrp unitarySplit3B 6) ∧
      ¬ GUOrbitEquiv intOrdGrp unitarySplit3A 6 unitarySplit3B 6 := by
  refine ⟨by decide, ?_, ?_⟩
  · apply (same_iff_perm intOrdGrp _ _).mpr
    change ([5, 2, 2, 1, 4, 4] : List Int).Perm [4, 4, 1, 2, 2, 5]
    decide
  · intro h
    have hq := h.2 5
    change (1 : Nat) = 0 at hq
    omega

end OMA

open OMA OMA.S_mo_121491

theorem OMA.solution : type_of% @OMA.S_mo_121491.main := by
  refine ⟨?_, ⟨?_, unitary_split_two, unitary_split_three⟩, ?_, ?_, ?_⟩
  · intro Q oQ g hg u v c d
    exact ⟨gsp_of_paired oQ hg, paired_of_gsp oQ⟩
  · intro Q oQ n hn u v c d hu hv
    exact inert_iff oQ hn hu hv
  · intro Q oQ g hg u v c d hf h
    exact gso_of_fixed oQ hg hf h
  · intro Q oQ g hg u c h
    exact gso_odd_example oQ hg u c h
  · intro g hg
    have h : intOrdGrp.add 0 0 ≠ 1 := by decide
    obtain ⟨v, hv⟩ := gso_odd_example intOrdGrp hg (fun _ => 0) 1 (fun _ => h)
    exact ⟨fun _ => 0, v, hv⟩
