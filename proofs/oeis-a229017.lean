import OMAStatements.S_oeis_a229017
import Mathlib

namespace OMA.P_oeis_a229017

open OMA.S_oeis_a229017

/-!
## Part 1: Median-of-3 order lemmas, Gap Elimination, and Binomial Expansion for ALL `n ≥ 1`
-/

private lemma median3_mono {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : Monotone f) (x y z : α) :
    f (median3 x y z) = median3 (f x) (f y) (f z) := by
  unfold median3
  rw [hf.map_max, hf.map_min, hf.map_min, hf.map_max]

private lemma median3_comm_12 {α : Type*} [LinearOrder α] (x y z : α) :
    median3 x y z = median3 y x z := by
  unfold median3; rw [min_comm x y, max_comm x y]

private lemma median3_comm_13 {α : Type*} [LinearOrder α] (x y z : α) :
    median3 x y z = median3 z y x := by
  unfold median3
  rcases le_total x y with hxy | hyx <;> rcases le_total y z with hyz | hzy <;>
    rcases le_total x z with hxz | hzx
  all_goals
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, *]
    try exact le_antisymm hyz (le_trans hzx hxy)
    try exact le_antisymm hxz (le_trans hzy hyx)
    try exact le_antisymm hxy (le_trans hyz hzx)
    try exact le_antisymm hyx (le_trans hxz hzy)
    try exact le_antisymm (le_trans hxz hzy) hyx

private lemma median3_comm_23 {α : Type*} [LinearOrder α] (x y z : α) :
    median3 x y z = median3 x z y := by
  rw [median3_comm_13, median3_comm_12, median3_comm_13]

private lemma median3_eq_mid {α : Type*} [LinearOrder α] {a b c : α}
    (h1 : a ≤ b) (h2 : b ≤ c) : median3 a b c = b := by
  unfold median3
  simp [min_eq_left h1, max_eq_right h1, min_eq_left h2]

private lemma median3_dup_12 {α : Type*} [LinearOrder α] (a b : α) : median3 a a b = a := by
  rcases le_total a b with h | h
  · exact median3_eq_mid le_rfl h
  · rw [median3_comm_13]; exact median3_eq_mid h le_rfl

private lemma median3_eq_max {α : Type*} [LinearOrder α] {a b c : α}
    (h1 : a ≤ c) (h2 : b ≤ c) : median3 a b c = max a b := by
  unfold median3
  rw [min_eq_left (max_le h1 h2), max_eq_right min_le_max]

private lemma median3_eq_min {α : Type*} [LinearOrder α] {a b c : α}
    (h1 : c ≤ a) (h2 : c ≤ b) : median3 a b c = min a b := by
  unfold median3
  rw [min_eq_right (le_trans h1 (le_max_left a b)), max_eq_left (le_min h1 h2)]

private lemma median3_ne_self_iff {α : Type*} [LinearOrder α] {x a b : α} :
    median3 x a b ≠ x ↔ (a < x ∧ b < x) ∨ (x < a ∧ x < b) := by
  constructor
  · intro hne
    rcases lt_trichotomy a x with ha | ha | ha <;> rcases lt_trichotomy b x with hb | hb | hb
    · exact Or.inl ⟨ha, hb⟩
    · subst hb; exfalso; exact hne (by rw [median3_comm_23]; exact median3_dup_12 _ a)
    · exfalso; exact hne (by rw [median3_comm_12]; exact median3_eq_mid ha.le hb.le)
    · subst ha; exfalso; exact hne (median3_dup_12 _ b)
    · subst ha; subst hb; exfalso; exact hne (median3_dup_12 _ _)
    · subst ha; exfalso; exact hne (median3_dup_12 _ b)
    · exfalso; exact hne (by rw [median3_comm_13, median3_comm_23]; exact median3_eq_mid hb.le ha.le)
    · subst hb; exfalso; exact hne (by rw [median3_comm_23]; exact median3_dup_12 _ a)
    · exact Or.inr ⟨ha, hb⟩
  · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · rw [median3_comm_13, median3_eq_max hb.le ha.le]; exact (max_lt hb ha).ne
    · rw [median3_comm_13, median3_eq_min hb.le ha.le]; exact (lt_min hb ha).ne'

private def inReal (n : ℕ) (y : Fin 7 → Fin (n + 1)) : Prop :=
  ∃ x : Fin 9 → Fin (n + 1), noAdjEq n x ∧ medArray n x = y

private lemma mem_img_iff (n : ℕ) (y : Fin 7 → Fin (n + 1)) :
    y ∈ (Finset.univ.filter (noAdjEq n)).image (medArray n) ↔ inReal n y := by
  simp [inReal]

/-- Helper for window containing `i0`: extract the two other indices of window `j`. -/
private lemma window_side_and_bound (n : ℕ) (x : Fin 9 → Fin (n + 1)) (y : Fin 7 → Fin (n + 1))
    (hmed : medArray n x = y) (T : Finset (Fin (n + 1))) (hyT : ∀ j : Fin 7, y j ∈ T)
    (i0 : Fin 9) (hi0 : x i0 ∉ T) (j : Fin 7)
    (hj : j.val = i0.val ∨ j.val + 1 = i0.val ∨ j.val + 2 = i0.val) :
    (y j < x i0 ∧ ∀ m : Fin 9, (m.val = j.val ∨ m.val = j.val + 1 ∨ m.val = j.val + 2) → m ≠ i0 → x m ≤ y j) ∨
    (x i0 < y j ∧ ∀ m : Fin 9, (m.val = j.val ∨ m.val = j.val + 1 ∨ m.val = j.val + 2) → m ≠ i0 → y j ≤ x m) := by
  have hmj : median3 (x ⟨j.val, by omega⟩) (x ⟨j.val + 1, by omega⟩) (x ⟨j.val + 2, by omega⟩) = y j :=
    congrFun hmed j
  have hyne : y j ≠ x i0 := fun h => hi0 (h ▸ hyT j)
  have h3 : ∀ (a b : Fin 9), median3 (x i0) (x a) (x b) = y j →
      (y j < x i0 ∧ x a ≤ y j ∧ x b ≤ y j) ∨ (x i0 < y j ∧ y j ≤ x a ∧ y j ≤ x b) := by
    intro a b heq
    have hne : median3 (x i0) (x a) (x b) ≠ x i0 := heq.trans_ne hyne
    rcases median3_ne_self_iff.mp hne with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [median3_comm_13, median3_eq_max hb.le ha.le] at heq
      left; rw [← heq]; exact ⟨max_lt hb ha, le_max_right _ _, le_max_left _ _⟩
    · rw [median3_comm_13, median3_eq_min hb.le ha.le] at heq
      right; rw [← heq]; exact ⟨lt_min hb ha, min_le_right _ _, min_le_left _ _⟩
  rcases hj with h0 | h1 | h2
  · have hi : (⟨j.val, by omega⟩ : Fin 9) = i0 := Fin.ext h0
    rw [hi] at hmj
    rcases h3 _ _ hmj with ⟨hlt, h1', h2'⟩ | ⟨hgt, h1', h2'⟩
    · left; refine ⟨hlt, fun m hm hne => ?_⟩
      rcases hm with m0 | m1 | m2
      · exact absurd (Fin.ext (by omega)) hne
      · rwa [show m = ⟨j.val + 1, by omega⟩ from Fin.ext m1]
      · rwa [show m = ⟨j.val + 2, by omega⟩ from Fin.ext m2]
    · right; refine ⟨hgt, fun m hm hne => ?_⟩
      rcases hm with m0 | m1 | m2
      · exact absurd (Fin.ext (by omega)) hne
      · rwa [show m = ⟨j.val + 1, by omega⟩ from Fin.ext m1]
      · rwa [show m = ⟨j.val + 2, by omega⟩ from Fin.ext m2]
  · have hi : (⟨j.val + 1, by omega⟩ : Fin 9) = i0 := Fin.ext h1
    rw [hi, median3_comm_12] at hmj
    rcases h3 _ _ hmj with ⟨hlt, h0', h2'⟩ | ⟨hgt, h0', h2'⟩
    · left; refine ⟨hlt, fun m hm hne => ?_⟩
      rcases hm with m0 | m1 | m2
      · rwa [show m = ⟨j.val, by omega⟩ from Fin.ext m0]
      · exact absurd (Fin.ext (by omega)) hne
      · rwa [show m = ⟨j.val + 2, by omega⟩ from Fin.ext m2]
    · right; refine ⟨hgt, fun m hm hne => ?_⟩
      rcases hm with m0 | m1 | m2
      · rwa [show m = ⟨j.val, by omega⟩ from Fin.ext m0]
      · exact absurd (Fin.ext (by omega)) hne
      · rwa [show m = ⟨j.val + 2, by omega⟩ from Fin.ext m2]
  · have hi : (⟨j.val + 2, by omega⟩ : Fin 9) = i0 := Fin.ext h2
    rw [hi, median3_comm_13] at hmj
    rcases h3 _ _ hmj with ⟨hlt, h1', h0'⟩ | ⟨hgt, h1', h0'⟩
    · left; refine ⟨hlt, fun m hm hne => ?_⟩
      rcases hm with m0 | m1 | m2
      · rwa [show m = ⟨j.val, by omega⟩ from Fin.ext m0]
      · rwa [show m = ⟨j.val + 1, by omega⟩ from Fin.ext m1]
      · exact absurd (Fin.ext (by omega)) hne
    · right; refine ⟨hgt, fun m hm hne => ?_⟩
      rcases hm with m0 | m1 | m2
      · rwa [show m = ⟨j.val, by omega⟩ from Fin.ext m0]
      · rwa [show m = ⟨j.val + 1, by omega⟩ from Fin.ext m1]
      · exact absurd (Fin.ext (by omega)) hne

private lemma snap_to_support (n : ℕ) (y : Fin 7 → Fin (n + 1))
    (T : Finset (Fin (n + 1)))
    (hyT : ∀ i : Fin 7, y i ∈ T)
    (h0T : (∀ i : Fin 7, (0 : Fin (n + 1)) < y i) → (0 : Fin (n + 1)) ∈ T)
    (hnT : (∀ i : Fin 7, y i < ⟨n, by omega⟩) → (⟨n, by omega⟩ : Fin (n + 1)) ∈ T)
    (hreal : inReal n y) :
    ∃ x : Fin 9 → Fin (n + 1), (∀ i : Fin 9, x i ∈ T) ∧ noAdjEq n x ∧ medArray n x = y := by
  have hstep : ∀ (cnt : ℕ) (x : Fin 9 → Fin (n + 1)),
      ((Finset.univ : Finset (Fin 9)).filter (fun i => x i ∉ T)).card ≤ cnt →
      noAdjEq n x → medArray n x = y →
      ∃ x' : Fin 9 → Fin (n + 1), (∀ i : Fin 9, x' i ∈ T) ∧ noAdjEq n x' ∧ medArray n x' = y := by
    intro cnt
    induction cnt with
    | zero =>
      intro x hcard hna hmed
      refine ⟨x, fun i => ?_, hna, hmed⟩
      by_contra hnm
      have hpos : 0 < ((Finset.univ : Finset (Fin 9)).filter (fun i => x i ∉ T)).card :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnm⟩⟩
      omega
    | succ cnt ih =>
      intro x hcard hna hmed
      by_cases hall : ∀ i : Fin 9, x i ∈ T
      · exact ⟨x, hall, hna, hmed⟩
      · have hex : ∃ i0 : Fin 9, x i0 ∉ T := by
          by_contra h; exact hall fun i => by by_contra hm; exact h ⟨i, hm⟩
        obtain ⟨i0, hi0⟩ := hex
        let Tlo := T.filter (fun t => t < x i0)
        let Thi := T.filter (fun t => x i0 < t)
        have hws := window_side_and_bound n x y hmed T hyT i0 hi0
        have hdisj : ∀ (j1 j2 : Fin 7) (m : Fin 9),
            (y j1 < x i0 ∧ x m ≤ y j1) → (x i0 < y j2 ∧ y j2 ≤ x m) → False := by
          intro j1 j2 m ⟨h1, h2⟩ ⟨h3, h4⟩
          exact absurd (le_trans h4 h2) (not_le.mpr (lt_trans h1 h3))
        -- All windows containing `i0` agree on whether `y j < x i0` or `x i0 < y j`:
        have hsame :
            (∀ j : Fin 7, (j.val = i0.val ∨ j.val + 1 = i0.val ∨ j.val + 2 = i0.val) →
              y j < x i0 ∧ ∀ m : Fin 9, (m.val = j.val ∨ m.val = j.val + 1 ∨ m.val = j.val + 2) → m ≠ i0 → x m ≤ y j) ∨
            (∀ j : Fin 7, (j.val = i0.val ∨ j.val + 1 = i0.val ∨ j.val + 2 = i0.val) →
              x i0 < y j ∧ ∀ m : Fin 9, (m.val = j.val ∨ m.val = j.val + 1 ∨ m.val = j.val + 2) → m ≠ i0 → y j ≤ x m) := by
          let j0 : Fin 7 := ⟨min i0.val 6, by omega⟩
          have hj0 : j0.val = i0.val ∨ j0.val + 1 = i0.val ∨ j0.val + 2 = i0.val := by dsimp [j0]; omega
          have hpair_agree : ∀ (j1 j2 : Fin 7),
              (j1.val = i0.val ∨ j1.val + 1 = i0.val ∨ j1.val + 2 = i0.val) →
              (j2.val = i0.val ∨ j2.val + 1 = i0.val ∨ j2.val + 2 = i0.val) →
              j1.val + 1 = j2.val → (y j1 < x i0 ↔ y j2 < x i0) := by
            intro j1 j2 hj1 hj2 hadj
            -- Shared index != i0: either j2.val or j2.val + 1!
            let ms : Fin 9 := if j2.val = i0.val then ⟨j2.val + 1, by omega⟩ else ⟨j2.val, by omega⟩
            have hms1 : ms.val = j1.val ∨ ms.val = j1.val + 1 ∨ ms.val = j1.val + 2 := by
              dsimp only [ms]; split_ifs <;> dsimp only [Fin.val_mk] <;> omega
            have hms2 : ms.val = j2.val ∨ ms.val = j2.val + 1 ∨ ms.val = j2.val + 2 := by
              dsimp only [ms]; split_ifs <;> dsimp only [Fin.val_mk] <;> omega
            have hms_ne : ms ≠ i0 := by
              dsimp only [ms]; split_ifs with h <;> intro heq <;> have hv := congrArg Fin.val heq <;> dsimp only [Fin.val_mk] at hv <;> omega
            rcases hws j1 hj1 with ⟨h1lt, h1b⟩ | ⟨h1gt, h1b⟩ <;>
              rcases hws j2 hj2 with ⟨h2lt, h2b⟩ | ⟨h2gt, h2b⟩
            · exact ⟨fun _ => h2lt, fun _ => h1lt⟩
            · exact False.elim (hdisj j1 j2 ms ⟨h1lt, h1b ms hms1 hms_ne⟩ ⟨h2gt, h2b ms hms2 hms_ne⟩)
            · exact False.elim (hdisj j2 j1 ms ⟨h2lt, h2b ms hms2 hms_ne⟩ ⟨h1gt, h1b ms hms1 hms_ne⟩)
            · exact ⟨fun h => absurd h (not_lt.mpr h1gt.le), fun h => absurd h (not_lt.mpr h2gt.le)⟩
          have hall_agree : ∀ j : Fin 7,
              (j.val = i0.val ∨ j.val + 1 = i0.val ∨ j.val + 2 = i0.val) →
              (y j < x i0 ↔ y j0 < x i0) := by
            intro j hj
            by_cases heq : j = j0
            · subst heq; rfl
            · have hdiff : j.val + 1 = j0.val ∨ j0.val + 1 = j.val ∨ j.val + 2 = j0.val := by
                have hne : j.val ≠ j0.val := fun h => heq (Fin.ext h)
                dsimp only [j0, Fin.val_mk] at hne ⊢; omega
              rcases hdiff with h1 | h2 | h3
              · exact hpair_agree j j0 hj hj0 h1
              · exact (hpair_agree j0 j hj0 hj h2).symm
              · let jm : Fin 7 := ⟨j.val + 1, by omega⟩
                have hjm : jm.val = i0.val ∨ jm.val + 1 = i0.val ∨ jm.val + 2 = i0.val := by
                  dsimp [jm, j0] at h3 ⊢; omega
                exact (hpair_agree j jm hj hjm (by dsimp [jm])).trans (hpair_agree jm j0 hjm hj0 (by dsimp [jm]; omega))
          rcases hws j0 hj0 with ⟨hlt0, _⟩ | ⟨hgt0, _⟩
          · left; intro j hj
            rcases hws j hj with h | ⟨hgt, _⟩
            · exact h
            · exact absurd ((hall_agree j hj).mpr hlt0) (not_lt.mpr hgt.le)
          · right; intro j hj
            rcases hws j hj with ⟨hlt, _⟩ | h
            · exact absurd ((hall_agree j hj).mp hlt) (not_lt.mpr hgt0.le)
            · exact h
        -- Choose replacement `w ∈ T` strictly on the SAME side of all neighbors as `x i0`!
        have hw_ex : ∃ w ∈ T,
            ((∀ j : Fin 7, (j.val = i0.val ∨ j.val + 1 = i0.val ∨ j.val + 2 = i0.val) →
                ∀ m : Fin 9, (m.val = j.val ∨ m.val = j.val + 1 ∨ m.val = j.val + 2) → m ≠ i0 →
                  x m < x i0 ∧ x m < w) ∨
             (∀ j : Fin 7, (j.val = i0.val ∨ j.val + 1 = i0.val ∨ j.val + 2 = i0.val) →
                ∀ m : Fin 9, (m.val = j.val ∨ m.val = j.val + 1 ∨ m.val = j.val + 2) → m ≠ i0 →
                  x i0 < x m ∧ w < x m)) := by
          rcases hsame with hall_lo | hall_hi
          · by_cases hthi : Thi.Nonempty
            · obtain ⟨w, hw⟩ := hthi
              refine ⟨w, (Finset.mem_filter.mp hw).1, Or.inl fun j hj m hm hne => ?_⟩
              have ⟨hylt, hle⟩ := hall_lo j hj
              have hxm := hle m hm hne
              exact ⟨lt_of_le_of_lt hxm hylt, lt_of_le_of_lt hxm (lt_trans hylt (Finset.mem_filter.mp hw).2)⟩
            · rw [Finset.not_nonempty_iff_eq_empty] at hthi
              have hy_lt : ∀ j : Fin 7, y j < ⟨n, by omega⟩ := by
                intro j
                have hnot : y j ∉ Thi := by rw [hthi]; simp
                have hle : y j ≤ x i0 := by
                  by_contra hgt; exact hnot (Finset.mem_filter.mpr ⟨hyT j, not_le.mp hgt⟩)
                have hne : y j ≠ x i0 := fun h => hi0 (h ▸ hyT j)
                exact lt_of_lt_of_le (lt_of_le_of_ne hle hne) (Fin.is_le _)
              have hn_mem : (⟨n, by omega⟩ : Fin (n + 1)) ∈ T := hnT hy_lt
              have hlt_n : x i0 < ⟨n, by omega⟩ := lt_of_le_of_ne (Fin.is_le _) (fun h => hi0 (h ▸ hn_mem))
              refine ⟨⟨n, by omega⟩, hn_mem, Or.inl fun j hj m hm hne => ?_⟩
              have ⟨hylt, hle⟩ := hall_lo j hj
              have hxm := hle m hm hne
              exact ⟨lt_of_le_of_lt hxm hylt, lt_of_le_of_lt hxm (lt_trans hylt hlt_n)⟩
          · by_cases htlo : Tlo.Nonempty
            · obtain ⟨w, hw⟩ := htlo
              refine ⟨w, (Finset.mem_filter.mp hw).1, Or.inr fun j hj m hm hne => ?_⟩
              have ⟨hygt, hge⟩ := hall_hi j hj
              have hxm := hge m hm hne
              exact ⟨lt_of_lt_of_le hygt hxm, lt_of_lt_of_le (lt_trans (Finset.mem_filter.mp hw).2 hygt) hxm⟩
            · rw [Finset.not_nonempty_iff_eq_empty] at htlo
              have hy_gt : ∀ j : Fin 7, (0 : Fin (n + 1)) < y j := by
                intro j
                have hnot : y j ∉ Tlo := by rw [htlo]; simp
                have hge : x i0 ≤ y j := by
                  by_contra hlt; exact hnot (Finset.mem_filter.mpr ⟨hyT j, not_le.mp hlt⟩)
                have hne : x i0 ≠ y j := fun h => hi0 (h.symm ▸ hyT j)
                exact lt_of_le_of_lt (Fin.zero_le _) (lt_of_le_of_ne hge hne)
              have h0_mem : (0 : Fin (n + 1)) ∈ T := h0T hy_gt
              have hgt_0 : (0 : Fin (n + 1)) < x i0 := lt_of_le_of_ne (Fin.zero_le _) (fun h => hi0 (h ▸ h0_mem))
              refine ⟨0, h0_mem, Or.inr fun j hj m hm hne => ?_⟩
              have ⟨hygt, hge⟩ := hall_hi j hj
              have hxm := hge m hm hne
              exact ⟨lt_of_lt_of_le hygt hxm, lt_of_lt_of_le (lt_trans hgt_0 hygt) hxm⟩
        obtain ⟨w, hwT, hw_side⟩ := hw_ex
        let x1 : Fin 9 → Fin (n + 1) := Function.update x i0 w
        have hna1 : noAdjEq n x1 := by
          intro i
          by_cases h1 : (⟨i.val, by omega⟩ : Fin 9) = i0
          · have h2 : (⟨i.val + 1, by omega⟩ : Fin 9) ≠ i0 := fun h => by
              have hv1 := congrArg Fin.val h; have hv2 := congrArg Fin.val h1; dsimp only [Fin.val_mk] at hv1 hv2; omega
            simp only [x1, h1, Function.update_self, Function.update_of_ne h2]
            let jw : Fin 7 := ⟨min i.val 6, by omega⟩
            have hjw : jw.val = i0.val ∨ jw.val + 1 = i0.val ∨ jw.val + 2 = i0.val := by
              have hv := congrArg Fin.val h1; dsimp only [jw, Fin.val_mk] at hv ⊢; omega
            have hmw : i.val + 1 = jw.val ∨ i.val + 1 = jw.val + 1 ∨ i.val + 1 = jw.val + 2 := by dsimp [jw]; omega
            rcases hw_side with hlt | hgt
            · exact (hlt jw hjw ⟨i.val + 1, by omega⟩ hmw h2).2.ne'
            · exact (hgt jw hjw ⟨i.val + 1, by omega⟩ hmw h2).2.ne
          · by_cases h2 : (⟨i.val + 1, by omega⟩ : Fin 9) = i0
            · simp only [x1, h2, Function.update_self, Function.update_of_ne h1]
              let jw : Fin 7 := ⟨min i.val 6, by omega⟩
              have hjw : jw.val = i0.val ∨ jw.val + 1 = i0.val ∨ jw.val + 2 = i0.val := by
                have hv := congrArg Fin.val h2; dsimp only [jw, Fin.val_mk] at hv ⊢; omega
              have hmw : i.val = jw.val ∨ i.val = jw.val + 1 ∨ i.val = jw.val + 2 := by dsimp [jw]; omega
              rcases hw_side with hlt | hgt
              · exact (hlt jw hjw ⟨i.val, by omega⟩ hmw h1).2.ne
              · exact (hgt jw hjw ⟨i.val, by omega⟩ hmw h1).2.ne'
            · simp only [x1, Function.update_of_ne h1, Function.update_of_ne h2]
              exact hna i
        have hmed1 : medArray n x1 = y := by
          funext j
          have hmj := congrFun hmed j
          simp only [medArray] at hmj ⊢
          rw [← hmj]
          have hrepl : ∀ (a b : Fin 9),
              (j.val = i0.val ∨ j.val + 1 = i0.val ∨ j.val + 2 = i0.val) →
              (a.val = j.val ∨ a.val = j.val + 1 ∨ a.val = j.val + 2) → a ≠ i0 →
              (b.val = j.val ∨ b.val = j.val + 1 ∨ b.val = j.val + 2) → b ≠ i0 →
              median3 w (x a) (x b) = median3 (x i0) (x a) (x b) := by
            intro a b hj ha hane hb hbne
            rcases hw_side with hlt | hgt
            · have ⟨ha1, ha2⟩ := hlt j hj a ha hane
              have ⟨hb1, hb2⟩ := hlt j hj b hb hbne
              rw [median3_comm_13 w, median3_comm_13 (x i0),
                  median3_eq_max hb2.le ha2.le, median3_eq_max hb1.le ha1.le]
            · have ⟨ha1, ha2⟩ := hgt j hj a ha hane
              have ⟨hb1, hb2⟩ := hgt j hj b hb hbne
              rw [median3_comm_13 w, median3_comm_13 (x i0),
                  median3_eq_min hb2.le ha2.le, median3_eq_min hb1.le ha1.le]
          by_cases h0 : (⟨j.val, by omega⟩ : Fin 9) = i0
          · have h1 : (⟨j.val + 1, by omega⟩ : Fin 9) ≠ i0 := fun h => by
              have hv1 := congrArg Fin.val h; have hv2 := congrArg Fin.val h0; dsimp only [Fin.val_mk] at hv1 hv2; omega
            have h2 : (⟨j.val + 2, by omega⟩ : Fin 9) ≠ i0 := fun h => by
              have hv1 := congrArg Fin.val h; have hv2 := congrArg Fin.val h0; dsimp only [Fin.val_mk] at hv1 hv2; omega
            simp only [x1, h0, Function.update_self, Function.update_of_ne h1, Function.update_of_ne h2]
            exact hrepl _ _ (Or.inl (congrArg Fin.val h0)) (Or.inr (Or.inl rfl)) h1 (Or.inr (Or.inr rfl)) h2
          · by_cases h1 : (⟨j.val + 1, by omega⟩ : Fin 9) = i0
            · have h2 : (⟨j.val + 2, by omega⟩ : Fin 9) ≠ i0 := fun h => by
                have hv1 := congrArg Fin.val h; have hv2 := congrArg Fin.val h1; dsimp only [Fin.val_mk] at hv1 hv2; omega
              simp only [x1, h1, Function.update_self, Function.update_of_ne h0, Function.update_of_ne h2]
              rw [median3_comm_12 _ w, median3_comm_12 _ (x i0)]
              exact hrepl _ _ (Or.inr (Or.inl (congrArg Fin.val h1))) (Or.inl rfl) h0 (Or.inr (Or.inr rfl)) h2
            · by_cases h2 : (⟨j.val + 2, by omega⟩ : Fin 9) = i0
              · simp only [x1, h2, Function.update_self, Function.update_of_ne h0, Function.update_of_ne h1]
                rw [median3_comm_13 _ _ w, median3_comm_13 _ _ (x i0)]
                exact hrepl _ _ (Or.inr (Or.inr (congrArg Fin.val h2))) (Or.inr (Or.inl rfl)) h1 (Or.inl rfl) h0
              · simp only [x1, Function.update_of_ne h0, Function.update_of_ne h1, Function.update_of_ne h2]
        have hcard1 : ((Finset.univ : Finset (Fin 9)).filter (fun i => x1 i ∉ T)).card ≤ cnt := by
          have hsub : (Finset.univ.filter (fun i => x1 i ∉ T)) ⊆ (Finset.univ.filter (fun i => x i ∉ T)).erase i0 := by
            intro k hk
            rw [Finset.mem_filter] at hk
            rw [Finset.mem_erase, Finset.mem_filter]
            by_cases hki : k = i0
            · subst hki; simp [x1, hwT] at hk
            · exact ⟨hki, Finset.mem_univ k, by simpa [x1, Function.update_of_ne hki] using hk.2⟩
          have hc := Finset.card_le_card hsub
          have hmem_i0 : i0 ∈ Finset.univ.filter (fun i => x i ∉ T) := Finset.mem_filter.mpr ⟨Finset.mem_univ i0, hi0⟩
          rw [Finset.card_erase_of_mem hmem_i0] at hc
          have hpos : 0 < (Finset.univ.filter (fun i => x i ∉ T)).card := Finset.card_pos.mpr ⟨i0, hmem_i0⟩
          omega
        exact ih x1 hcard1 hna1 hmed1
  rcases hreal with ⟨x, hna, hmed⟩
  exact hstep 9 x (by have := Finset.card_le_univ (Finset.univ.filter (fun i : Fin 9 => x i ∉ T)); simpa using this) hna hmed

/-- No realizable array can be identically `0` or identically `n`. -/
private lemma not_inReal_const_zero (n : ℕ) (y : Fin 7 → Fin (n + 1)) (h0 : ∀ i, y i = 0) :
    ¬ inReal n y := by
  rintro ⟨x, hna, hmed⟩
  have hm0 : median3 (x 0) (x 1) (x 2) = 0 := (congrFun hmed 0).trans (h0 0)
  have hm1 : median3 (x 1) (x 2) (x 3) = 0 := (congrFun hmed 1).trans (h0 1)
  have h01 : x 0 ≠ x 1 := hna 0
  have h12 : x 1 ≠ x 2 := hna 1
  have h23 : x 2 ≠ x 3 := hna 2
  have hx1_pos : (0 : Fin (n + 1)) < x 1 ∨ (0 : Fin (n + 1)) < x 2 := by
    by_contra h
    have h1 : x 1 = 0 := le_antisymm (not_lt.mp fun hc => h (Or.inl hc)) (Fin.zero_le _)
    have h2 : x 2 = 0 := le_antisymm (not_lt.mp fun hc => h (Or.inr hc)) (Fin.zero_le _)
    exact h12 (h1.trans h2.symm)
  -- At least two of (x 0, x 1, x 2) are 0; since x 0 ≠ x 1 and x 1 ≠ x 2, must be x 0 = 0, x 2 = 0, x 1 > 0!
  have htwo0 : ∀ a b c : Fin (n + 1), median3 a b c = 0 → a ≠ b → b ≠ c → a = 0 ∧ c = 0 := by
    intro a b c hm hab hbc
    by_cases ha : a = 0
    · by_cases hc : c = 0
      · exact ⟨ha, hc⟩
      · have hb : b ≠ 0 := fun h => hab (ha.trans h.symm)
        have hlt1 : (0 : Fin (n + 1)) < b := lt_of_le_of_ne (Fin.zero_le _) hb.symm
        have hlt2 : (0 : Fin (n + 1)) < c := lt_of_le_of_ne (Fin.zero_le _) (Ne.symm hc)
        rw [ha, median3_comm_13, median3_eq_min hlt2.le hlt1.le] at hm
        exact absurd hm (lt_min hlt2 hlt1).ne'
    · by_cases hb : b = 0
      · exfalso
        have hlt1 : (0 : Fin (n + 1)) < a := lt_of_le_of_ne (Fin.zero_le _) (Ne.symm ha)
        have hc : c ≠ 0 := fun h => hbc (hb.trans h.symm)
        have hlt2 : (0 : Fin (n + 1)) < c := lt_of_le_of_ne (Fin.zero_le _) (Ne.symm hc)
        rw [hb, median3_comm_12, median3_comm_13, median3_eq_min hlt2.le hlt1.le] at hm
        exact absurd hm (lt_min hlt2 hlt1).ne'
      · exfalso
        have hlt1 : (0 : Fin (n + 1)) < a := lt_of_le_of_ne (Fin.zero_le _) (Ne.symm ha)
        have hlt2 : (0 : Fin (n + 1)) < b := lt_of_le_of_ne (Fin.zero_le _) (Ne.symm hb)
        rcases le_total a b with h | h
        · have hge : (0 : Fin (n + 1)) < median3 a b c := by
            unfold median3; exact lt_of_lt_of_le (lt_min hlt1 hlt2) (le_max_left _ _)
          exact hge.ne' hm
        · have hge : (0 : Fin (n + 1)) < median3 a b c := by
            unfold median3; exact lt_of_lt_of_le (lt_min hlt1 hlt2) (le_max_left _ _)
          exact hge.ne' hm
  have ⟨_, hx2⟩ := htwo0 (x 0) (x 1) (x 2) hm0 h01 h12
  have ⟨hx1, _⟩ := htwo0 (x 1) (x 2) (x 3) hm1 h12 h23
  exact h12 (hx1.trans hx2.symm)

private lemma not_inReal_const_top (n : ℕ) (y : Fin 7 → Fin (n + 1))
    (hn : ∀ i, y i = ⟨n, by omega⟩) : ¬ inReal n y := by
  rintro ⟨x, hna, hmed⟩
  let x' : Fin 9 → Fin (n + 1) := fun i => ⟨n - (x i).val, by omega⟩
  have hna' : noAdjEq n x' := by
    intro i heq
    apply hna i
    ext
    have := congrArg Fin.val heq
    dsimp [x'] at this
    have h1 := (x ⟨i.val, by omega⟩).isLt
    have h2 := (x ⟨i.val + 1, by omega⟩).isLt
    omega
  have hrev_med : ∀ a b c : Fin (n + 1),
      median3 (⟨n - a.val, by omega⟩ : Fin (n + 1)) ⟨n - b.val, by omega⟩ ⟨n - c.val, by omega⟩ =
      ⟨n - (median3 a b c).val, by omega⟩ := by
    intro a b c
    unfold median3
    ext
    have hval_max : ∀ u v : Fin (n + 1), (max u v).val = max u.val v.val := fun u v => by
      simp only [max_def, Fin.le_iff_val_le_val]; split_ifs <;> rfl
    have hval_min : ∀ u v : Fin (n + 1), (min u v).val = min u.val v.val := fun u v => by
      simp only [min_def, Fin.le_iff_val_le_val]; split_ifs <;> rfl
    simp only [hval_max, hval_min, Fin.val_mk]
    have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
    omega
  have hmed' : medArray n x' = fun _ => (0 : Fin (n + 1)) := by
    ext j
    simp only [medArray, x', hrev_med]
    have hm := (congrFun hmed j).trans (hn j)
    simp only [medArray] at hm
    rw [hm]
    simp
  exact not_inReal_const_zero n (fun _ => 0) (fun _ => rfl) ⟨x', hna', hmed'⟩

/-- Canonical patterns: `(k ∈ 1..7, g0, gk, p : Fin 7 → Fin k)` with `p` surjective. -/
private structure Pat where
  k : Fin 7
  g0 : Bool
  gk : Bool
  p : Fin 7 → Fin (k.val + 1)
  deriving DecidableEq

private instance : Fintype Pat :=
  Fintype.ofEquiv (Σ k : Fin 7, Bool × Bool × (Fin 7 → Fin (k.val + 1)))
    { toFun := fun ⟨k, g0, gk, p⟩ => ⟨k, g0, gk, p⟩
      invFun := fun ⟨k, g0, gk, p⟩ => ⟨k, g0, gk, p⟩
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }

private def Pat.isSurj (P : Pat) : Prop := Function.Surjective P.p

private def Pat.isReal (P : Pat) : Prop :=
  P.isSurj ∧ (P.k.val = 0 → P.g0 = true ∧ P.gk = true) ∧
  let M := P.k.val + 1 + P.g0.toNat + P.gk.toNat
  ∃ x : Fin 9 → Fin M,
    (∀ i : Fin 8, x ⟨i.val, by omega⟩ ≠ x ⟨i.val + 1, by omega⟩) ∧
    (∀ j : Fin 7, median3 (x ⟨j.val, by omega⟩) (x ⟨j.val + 1, by omega⟩) (x ⟨j.val + 2, by omega⟩) =
      ⟨(P.p j).val + P.g0.toNat, by have := (P.p j).isLt; omega⟩)

private def Pat.rank (P : Pat) : Fin 8 :=
  ⟨P.k.val + 1 + P.g0.toNat + P.gk.toNat - 2, by
    have := P.k.isLt; cases P.g0 <;> cases P.gk <;> simp <;> omega⟩

private lemma card_filter_lt_orderEmbOfFin {α : Type*} [LinearOrder α] (S : Finset α)
    {m : ℕ} (hm : S.card = m) (idx : Fin m) :
    (S.filter (· < S.orderEmbOfFin hm idx)).card = idx.val := by
  let e := S.orderEmbOfFin hm
  have hbij : (S.filter (· < e idx)).card = (Finset.range idx.val).card := by
    refine Finset.card_bij (fun t ht => (Classical.choose (show ∃ u, e u = t from by
      have : t ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp ht).1
      exact this)).val) ?_ ?_ ?_
    · intro t ht
      have hs := Classical.choose_spec (show ∃ u, e u = t from by
        have : t ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp ht).1
        exact this)
      rw [Finset.mem_filter] at ht
      exact Finset.mem_range.mpr (e.strictMono.lt_iff_lt.mp (by rw [hs]; exact ht.2))
    · intro t1 ht1 t2 ht2 hval
      have hs1 := Classical.choose_spec (show ∃ u, e u = t1 from by
        have : t1 ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp ht1).1
        exact this)
      have hs2 := Classical.choose_spec (show ∃ u, e u = t2 from by
        have : t2 ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp ht2).1
        exact this)
      rw [← hs1, ← hs2, Fin.ext hval]
    · intro r hr
      rw [Finset.mem_range] at hr
      let u : Fin m := ⟨r, lt_trans hr idx.isLt⟩
      refine ⟨e u, Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem S hm u, e.strictMono hr⟩, ?_⟩
      exact congrArg Fin.val (e.injective (Classical.choose_spec (show ∃ u', e u' = e u from ⟨u, rfl⟩)))
  rw [hbij, Finset.card_range]

set_option maxHeartbeats 4000000 in
/-- Key theorem: `a n` is a fixed `ℕ`-linear combination of `Nat.choose (n - 1) r` for `r : Fin 8`,
valid for ALL `n ≥ 1`! -/
private lemma a_binomial_expansion :
    ∃ C : Fin 8 → ℕ, ∀ n : ℕ, 1 ≤ n →
      a n = ∑ r : Fin 8, C r * Nat.choose (n - 1) r.val := by
  classical
  let RealPats : Finset Pat := Finset.univ.filter Pat.isReal
  refine ⟨fun r => (RealPats.filter (fun P => P.rank = r)).card, fun n hn => ?_⟩
  -- For a given `n ≥ 1`, bijection between `Img n` and `Σ P ∈ RealPats, powersetCard P.rank.val (Ioo 0 n)`!
  let Img := (Finset.univ.filter (noAdjEq n)).image (medArray n)
  let Ioo_fin : Finset (Fin (n + 1)) := (Finset.univ : Finset (Fin (n + 1))).filter (fun t => 0 < t.val ∧ t.val < n)
  have hIoo_card : Ioo_fin.card = n - 1 := by
    have hbij : Ioo_fin.card = (Finset.Ioo 0 n).card := by
      refine Finset.card_bij (fun t _ => t.val) ?_ ?_ ?_
      · intro t ht; rw [Finset.mem_filter] at ht; exact Finset.mem_Ioo.mpr ht.2
      · intro t1 _ t2 _ h; exact Fin.ext h
      · intro m hm; rw [Finset.mem_Ioo] at hm
        exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
    rw [hbij, Nat.card_Ioo]; omega
  let RHS := RealPats.sigma (fun P => Ioo_fin.powersetCard P.rank.val)
  have hRHS_card : RHS.card = ∑ r : Fin 8, (RealPats.filter (fun P => P.rank = r)).card * Nat.choose (n - 1) r.val := by
    rw [Finset.card_sigma]
    simp_rw [Finset.card_powersetCard, hIoo_card]
    rw [← Finset.sum_fiberwise_of_maps_to (g := Pat.rank) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_congr rfl (fun P hP => by rw [(Finset.mem_filter.mp hP).2]), Finset.sum_const, smul_eq_mul]
  unfold a
  rw [← hRHS_card]
  -- Construct explicit forward map `toPair : Img → RHS` and backward map `fromPair : RHS → Img`!
  let supp (y : Fin 7 → Fin (n + 1)) : Finset (Fin (n + 1)) := Finset.univ.image y
  have hsupp_pos : ∀ y, 1 ≤ (supp y).card := fun y =>
    Finset.card_pos.mpr ⟨y 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩⟩
  have hsupp_le : ∀ y, (supp y).card ≤ 7 := fun y =>
    le_trans Finset.card_image_le (by simp)
  let fromPair (Q : Σ _ : Pat, Finset (Fin (n + 1))) : Fin 7 → Fin (n + 1) :=
    let P := Q.1
    let U := Q.2
    let S : Finset (Fin (n + 1)) :=
      (if P.g0 then U else insert 0 U) ∪ (if P.gk then ∅ else {⟨n, by omega⟩})
    if hS : S.card = P.k.val + 1 then
      fun j => S.orderEmbOfFin hS (P.p j)
    else fun _ => 0
  have hfrom_S_card : ∀ Q ∈ RHS,
      let P := Q.1
      let U := Q.2
      let S : Finset (Fin (n + 1)) :=
        (if P.g0 then U else insert 0 U) ∪ (if P.gk then ∅ else {⟨n, by omega⟩})
      S.card = P.k.val + 1 ∧
      ((0 : Fin (n + 1)) ∈ S ↔ P.g0 = false) ∧
      ((⟨n, by omega⟩ : Fin (n + 1)) ∈ S ↔ P.gk = false) ∧
      (S.filter (fun t => 0 < t.val ∧ t.val < n)) = U := by
    intro ⟨P, U⟩ hQ
    rw [Finset.mem_sigma, Finset.mem_powersetCard] at hQ
    rcases hQ with ⟨hP, hUsub, hUcard⟩
    dsimp only at hP hUsub hUcard
    rw [Finset.mem_filter] at hP
    have hPr := hP.2
    have h0U : (0 : Fin (n + 1)) ∉ U := fun h => by
      have := (Finset.mem_filter.mp (hUsub h)).2; dsimp at this; omega
    have hnU : (⟨n, by omega⟩ : Fin (n + 1)) ∉ U := fun h => by
      have := (Finset.mem_filter.mp (hUsub h)).2; dsimp at this; omega
    have h0n : (0 : Fin (n + 1)) ≠ ⟨n, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    dsimp only
    let S : Finset (Fin (n + 1)) :=
      (if P.g0 then U else insert 0 U) ∪ (if P.gk then ∅ else {⟨n, by omega⟩})
    have hcard : S.card = P.k.val + 1 := by
      have hr : P.rank.val = P.k.val + 1 + P.g0.toNat + P.gk.toNat - 2 := rfl
      have hge2 : 2 ≤ P.k.val + 1 + P.g0.toNat + P.gk.toNat := by
        by_cases hk0 : P.k.val = 0
        · have ⟨hg0, hgk⟩ := hPr.2.1 hk0; simp [hk0, hg0, hgk]
        · omega
      cases hg0 : P.g0 <;> cases hgk : P.gk <;>
        simp only [S, hg0, hgk, ↓reduceIte, Bool.false_eq_true, Finset.union_empty,
          Finset.union_singleton, Finset.card_insert_of_notMem, h0U, hnU,
          Finset.mem_insert, h0n.symm, or_self, not_false_eq_true] at * <;>
        simp only [hr, hg0, hgk, Bool.toNat_true, Bool.toNat_false] at hUcard hge2 <;> omega
    refine ⟨hcard, ?_, ?_, ?_⟩
    · cases hg0 : P.g0 <;> cases hgk : P.gk <;>
        simp [S, hg0, hgk, h0U, h0n]
    · cases hg0 : P.g0 <;> cases hgk : P.gk <;>
        simp [S, hg0, hgk, hnU, h0n.symm]
    · ext t
      simp only [Finset.mem_filter]
      cases hg0 : P.g0 <;> cases hgk : P.gk <;>
        simp only [S, hg0, hgk, ↓reduceIte, Bool.false_eq_true, Finset.union_empty,
          Finset.union_singleton, Finset.mem_insert]
      · constructor
        · rintro ⟨rfl | rfl | ht, h1, h2⟩
          · dsimp at h1 h2; omega
          · dsimp at h1 h2; omega
          · exact ht
        · intro ht; exact ⟨Or.inr (Or.inr ht), (Finset.mem_filter.mp (hUsub ht)).2⟩
      · constructor
        · rintro ⟨rfl | ht, h1, h2⟩
          · dsimp at h1 h2; omega
          · exact ht
        · intro ht; exact ⟨Or.inr ht, (Finset.mem_filter.mp (hUsub ht)).2⟩
      · constructor
        · rintro ⟨rfl | ht, h1, h2⟩
          · dsimp at h1 h2; omega
          · exact ht
        · intro ht; exact ⟨Or.inr ht, (Finset.mem_filter.mp (hUsub ht)).2⟩
      · constructor
        · rintro ⟨ht, _, _⟩; exact ht
        · intro ht; exact ⟨ht, (Finset.mem_filter.mp (hUsub ht)).2⟩
  have hfrom_mem : ∀ Q ∈ RHS, fromPair Q ∈ Img := by
    intro ⟨P, U⟩ hQ
    have ⟨hcard, h0S, hnS, _⟩ := hfrom_S_card ⟨P, U⟩ hQ
    rw [Finset.mem_sigma, Finset.mem_powersetCard] at hQ
    have hPr := (Finset.mem_filter.mp hQ.1).2
    dsimp only at hcard h0S hnS hPr
    let S : Finset (Fin (n + 1)) :=
      (if P.g0 then U else insert 0 U) ∪ (if P.gk then ∅ else {⟨n, by omega⟩})
    have hy_eq : fromPair ⟨P, U⟩ = fun j => S.orderEmbOfFin hcard (P.p j) := by
      simp [fromPair, S, hcard]
    rw [mem_img_iff, hy_eq]
    rcases hPr.2.2 with ⟨x, hna_x, hmed_x⟩
    let M := P.k.val + 1 + P.g0.toNat + P.gk.toNat
    -- Build strictly monotone map `φ : Fin M → Fin (n + 1)`!
    let φ : Fin M → Fin (n + 1) := fun t =>
      if h0 : P.g0 = true ∧ t.val = 0 then 0
      else if hk : t.val - P.g0.toNat < P.k.val + 1 then
        S.orderEmbOfFin hcard ⟨t.val - P.g0.toNat, hk⟩
      else ⟨n, by omega⟩
    have hφ_strict : StrictMono φ := by
      intro a b hab
      have haM : a.val < P.k.val + 1 + P.g0.toNat + P.gk.toNat := a.isLt
      have hbM : b.val < P.k.val + 1 + P.g0.toNat + P.gk.toNat := b.isLt
      have habv : a.val < b.val := hab
      have h0_lt_S : P.g0 = true → ∀ idx : Fin (P.k.val + 1), (0 : Fin (n + 1)) < S.orderEmbOfFin hcard idx := by
        intro hg0 idx
        have hmem := Finset.orderEmbOfFin_mem S hcard idx
        have hne : S.orderEmbOfFin hcard idx ≠ 0 := fun h => by
          have h0in : (0 : Fin (n + 1)) ∈ S := by rw [← h]; exact hmem
          have := h0S.mp h0in; simp [hg0] at this
        exact lt_of_le_of_ne (Fin.zero_le _) hne.symm
      have hS_lt_n : P.gk = true → ∀ idx : Fin (P.k.val + 1), S.orderEmbOfFin hcard idx < ⟨n, by omega⟩ := by
        intro hgk idx
        have hmem := Finset.orderEmbOfFin_mem S hcard idx
        have hne : S.orderEmbOfFin hcard idx ≠ ⟨n, by omega⟩ := fun h => by
          have hnin : (⟨n, by omega⟩ : Fin (n + 1)) ∈ S := by rw [← h]; exact hmem
          have := hnS.mp hnin; simp [hgk] at this
        exact lt_of_le_of_ne (Fin.is_le _) hne
      dsimp only [φ]
      by_cases ha0 : P.g0 = true ∧ a.val = 0
      · have hb0 : ¬ (P.g0 = true ∧ b.val = 0) := fun h => by omega
        rw [dif_pos ha0, dif_neg hb0]
        by_cases hbk : b.val - P.g0.toNat < P.k.val + 1
        · rw [dif_pos hbk]; exact h0_lt_S ha0.1 _
        · rw [dif_neg hbk]; show (0 : Fin (n + 1)).val < n; simp; omega
      · have hb0 : ¬ (P.g0 = true ∧ b.val = 0) := fun h => by omega
        rw [dif_neg ha0, dif_neg hb0]
        by_cases hak : a.val - P.g0.toNat < P.k.val + 1
        · rw [dif_pos hak]
          by_cases hbk : b.val - P.g0.toNat < P.k.val + 1
          · rw [dif_pos hbk]
            apply (S.orderEmbOfFin hcard).strictMono
            show a.val - P.g0.toNat < b.val - P.g0.toNat
            cases hg0 : P.g0
            · simp only [Bool.toNat_false]; omega
            · have ha_pos : 0 < a.val := by
                by_contra h0; exact ha0 ⟨hg0, by omega⟩
              simp only [Bool.toNat_true]; omega
          · rw [dif_neg hbk]
            have hgk : P.gk = true := by
              cases h : P.gk
              · exfalso; simp only [h, Bool.toNat_false] at hbM; cases h0 : P.g0 <;> simp only [h0, Bool.toNat_false, Bool.toNat_true] at hbM hbk <;> omega
              · rfl
            exact hS_lt_n hgk _
        · exfalso
          cases h0 : P.g0 <;> cases h1 : P.gk <;> simp only [h0, h1, Bool.toNat_false, Bool.toNat_true] at haM hbM hak <;> omega
    refine ⟨fun i => φ (x i), ?_, ?_⟩
    · intro i heq
      exact hna_x i (hφ_strict.injective heq)
    · funext j
      simp only [medArray]
      rw [← median3_mono hφ_strict.monotone, hmed_x j]
      dsimp only [φ]
      have hpj := (P.p j).isLt
      have hne0 : ¬ (P.g0 = true ∧ (P.p j).val + P.g0.toNat = 0) := by
        cases P.g0 <;> simp
      have hlt : (P.p j).val + P.g0.toNat - P.g0.toNat < P.k.val + 1 := by omega
      simp only [hne0, hlt, ↓reduceDIte]
      apply congrArg (S.orderEmbOfFin hcard)
      exact Fin.ext (by dsimp only; omega)
  have hfrom_inj : ∀ Q1 ∈ RHS, ∀ Q2 ∈ RHS, fromPair Q1 = fromPair Q2 → Q1 = Q2 := by
    intro ⟨P1, U1⟩ hQ1 ⟨P2, U2⟩ hQ2 heq
    have ⟨hc1, h01, hn1, hU1⟩ := hfrom_S_card ⟨P1, U1⟩ hQ1
    have ⟨hc2, h02, hn2, hU2⟩ := hfrom_S_card ⟨P2, U2⟩ hQ2
    have hP1r := (Finset.mem_filter.mp (Finset.mem_sigma.mp hQ1).1).2
    have hP2r := (Finset.mem_filter.mp (Finset.mem_sigma.mp hQ2).1).2
    dsimp only at hc1 h01 hn1 hU1 hc2 h02 hn2 hU2 hP1r hP2r
    let S1 : Finset (Fin (n + 1)) :=
      (if P1.g0 then U1 else insert 0 U1) ∪ (if P1.gk then ∅ else {⟨n, by omega⟩})
    let S2 : Finset (Fin (n + 1)) :=
      (if P2.g0 then U2 else insert 0 U2) ∪ (if P2.gk then ∅ else {⟨n, by omega⟩})
    have himg1 : Finset.univ.image (fromPair ⟨P1, U1⟩) = S1 := by
      ext t
      simp only [Finset.mem_image, Finset.mem_univ, true_and, fromPair, S1, hc1, ↓reduceDIte]
      constructor
      · rintro ⟨j, rfl⟩; exact Finset.orderEmbOfFin_mem S1 hc1 (P1.p j)
      · intro ht
        have hmem : t ∈ Set.range (S1.orderEmbOfFin hc1) := by rw [Finset.range_orderEmbOfFin]; exact ht
        rcases hmem with ⟨idx, rfl⟩
        rcases hP1r.1 idx with ⟨j, hj⟩
        exact ⟨j, by rw [hj]⟩
    have himg2 : Finset.univ.image (fromPair ⟨P2, U2⟩) = S2 := by
      ext t
      simp only [Finset.mem_image, Finset.mem_univ, true_and, fromPair, S2, hc2, ↓reduceDIte]
      constructor
      · rintro ⟨j, rfl⟩; exact Finset.orderEmbOfFin_mem S2 hc2 (P2.p j)
      · intro ht
        have hmem : t ∈ Set.range (S2.orderEmbOfFin hc2) := by rw [Finset.range_orderEmbOfFin]; exact ht
        rcases hmem with ⟨idx, rfl⟩
        rcases hP2r.1 idx with ⟨j, hj⟩
        exact ⟨j, by rw [hj]⟩
    have hS : S1 = S2 := by rw [← himg1, ← himg2, heq]
    have hU : U1 = U2 := by
      have hU1' : S1.filter (fun t => 0 < t.val ∧ t.val < n) = U1 := hU1
      have hU2' : S2.filter (fun t => 0 < t.val ∧ t.val < n) = U2 := hU2
      rw [← hU1', ← hU2', hS]
    have hk : P1.k = P2.k := by
      ext
      have h1 : S1.card = P1.k.val + 1 := hc1
      have h2 : S2.card = P2.k.val + 1 := hc2
      rw [hS] at h1; omega
    have hg0 : P1.g0 = P2.g0 := by
      have h0eq : ((0 : Fin (n + 1)) ∈ S1) ↔ ((0 : Fin (n + 1)) ∈ S2) := by rw [hS]
      have hiff : (P1.g0 = false) ↔ (P2.g0 = false) := h01.symm.trans (h0eq.trans h02)
      cases h1 : P1.g0 <;> cases h2 : P2.g0 <;> simp_all
    have hgk : P1.gk = P2.gk := by
      have hneq : ((⟨n, by omega⟩ : Fin (n + 1)) ∈ S1) ↔ ((⟨n, by omega⟩ : Fin (n + 1)) ∈ S2) := by rw [hS]
      have hiff : (P1.gk = false) ↔ (P2.gk = false) := hn1.symm.trans (hneq.trans hn2)
      cases h1 : P1.gk <;> cases h2 : P2.gk <;> simp_all
    have hP : P1 = P2 := by
      cases P1 with | mk k1 g01 gk1 p1 =>
      cases P2 with | mk k2 g02 gk2 p2 =>
      dsimp only at hk hg0 hgk
      subst hk; subst hg0; subst hgk
      congr 1
      ext j
      have hfj := congrFun heq j
      simp only [fromPair, S1, S2, hc1, hc2, ↓reduceDIte] at hfj
      have hemb : S1.orderEmbOfFin hc1 = S2.orderEmbOfFin hc2 := by
        have haux : ∀ (A B : Finset (Fin (n + 1))) (h : A = B)
            (hA : A.card = k1.val + 1) (hB : B.card = k1.val + 1),
            A.orderEmbOfFin hA = B.orderEmbOfFin hB := by
          rintro A _ rfl _ _; rfl
        exact haux S1 S2 hS hc1 hc2
      rw [hemb] at hfj
      exact congrArg Fin.val ((S2.orderEmbOfFin hc2).injective hfj)
    subst hP; subst hU; rfl
  have hfrom_surj : ∀ y ∈ Img, ∃ Q ∈ RHS, fromPair Q = y := by
    intro y hy
    have hreal : inReal n y := (mem_img_iff n y).mp hy
    let S := supp y
    have hS1 : 1 ≤ S.card := hsupp_pos y
    have hS7 : S.card ≤ 7 := hsupp_le y
    let k : Fin 7 := ⟨S.card - 1, by omega⟩
    have hk_eq : S.card = k.val + 1 := by dsimp [k]; omega
    let e := S.orderEmbOfFin hk_eq
    have hp_ex : ∀ j : Fin 7, ∃ idx : Fin (k.val + 1), e idx = y j := by
      intro j
      have hmem : y j ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
      exact hmem
    let p : Fin 7 → Fin (k.val + 1) := fun j => Classical.choose (hp_ex j)
    have hp_spec : ∀ j : Fin 7, e (p j) = y j := fun j => Classical.choose_spec (hp_ex j)
    have hp_surj : Function.Surjective p := by
      intro idx
      have hmem : e idx ∈ S := Finset.orderEmbOfFin_mem S hk_eq idx
      rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
      exact ⟨j, e.injective (by rw [hp_spec, hj])⟩
    let g0 : Bool := decide ((0 : Fin (n + 1)) ∉ S)
    let gk : Bool := decide ((⟨n, by omega⟩ : Fin (n + 1)) ∉ S)
    have hk0_ends : k.val = 0 → g0 = true ∧ gk = true := by
      intro hk0
      have hc1 : S.card = 1 := by omega
      constructor
      · simp only [g0, decide_eq_true_eq]
        intro h0in
        have hSeq : S = {0} := (Finset.eq_singleton_iff_unique_mem.mpr ⟨h0in, fun t ht => by
          have := Finset.card_eq_one.mp hc1
          rcases this with ⟨a, ha⟩
          rw [ha] at h0in ht
          rw [Finset.mem_singleton] at h0in ht
          rw [ht, ← h0in]⟩)
        apply not_inReal_const_zero n y _ hreal
        intro j
        have hj : y j ∈ S := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
        rw [hSeq, Finset.mem_singleton] at hj; exact hj
      · simp only [gk, decide_eq_true_eq]
        intro hnin
        have hSeq : S = {⟨n, by omega⟩} := (Finset.eq_singleton_iff_unique_mem.mpr ⟨hnin, fun t ht => by
          rcases Finset.card_eq_one.mp hc1 with ⟨a, ha⟩
          rw [ha] at hnin ht
          rw [Finset.mem_singleton] at hnin ht
          rw [ht, ← hnin]⟩)
        apply not_inReal_const_top n y _ hreal
        intro j
        have hj : y j ∈ S := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
        rw [hSeq, Finset.mem_singleton] at hj; exact hj
    let P : Pat := ⟨k, g0, gk, p⟩
    -- Prove `P.isReal` using `snap_to_support`!
    let T : Finset (Fin (n + 1)) :=
      (if g0 then insert 0 S else S) ∪ (if gk then {⟨n, by omega⟩} else ∅)
    have hT_card : T.card = k.val + 1 + g0.toNat + gk.toNat := by
      have h0n : (0 : Fin (n + 1)) ≠ ⟨n, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      cases hg0 : g0 <;> cases hgk : gk
      · simp [T, hg0, hgk, hk_eq]
      · have hnin : (⟨n, by omega⟩ : Fin (n + 1)) ∉ S := of_decide_eq_true hgk
        simp [T, hg0, hgk, hnin, hk_eq]
      · have h0in : (0 : Fin (n + 1)) ∉ S := of_decide_eq_true hg0
        simp [T, hg0, hgk, h0in, hk_eq]
      · have h0in : (0 : Fin (n + 1)) ∉ S := of_decide_eq_true hg0
        have hnin : (⟨n, by omega⟩ : Fin (n + 1)) ∉ S := of_decide_eq_true hgk
        simp only [T, hg0, hgk, ↓reduceIte, Finset.union_singleton, Bool.toNat_true]
        rw [Finset.card_insert_of_notMem (by simp [h0n.symm, hnin]), Finset.card_insert_of_notMem h0in, hk_eq]
    have hPreal : P.isReal := by
      refine ⟨hp_surj, hk0_ends, ?_⟩
      obtain ⟨x, hxT, hna_x, hmed_x⟩ := snap_to_support n y T
        (fun j => by
          have hj : y j ∈ S := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
          dsimp [T]; split_ifs <;> simp [hj])
        (fun hpos => by
          have h0not : (0 : Fin (n + 1)) ∉ S := by
            intro hm; rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩
            have := hpos j; rw [hj] at this; exact lt_irrefl _ this
          have hg0t : g0 = true := decide_eq_true h0not
          simp [T, hg0t])
        (fun hlt => by
          have hnnot : (⟨n, by omega⟩ : Fin (n + 1)) ∉ S := by
            intro hm; rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩
            have := hlt j; rw [hj] at this; exact lt_irrefl _ this
          have hgkt : gk = true := decide_eq_true hnnot
          simp [T, hgkt])
        hreal
      let eT := T.orderEmbOfFin hT_card
      have hx_ex : ∀ i : Fin 9, ∃ idx : Fin (k.val + 1 + g0.toNat + gk.toNat), eT idx = x i := by
        intro i
        have : x i ∈ Set.range eT := by rw [Finset.range_orderEmbOfFin]; exact hxT i
        exact this
      let x' : Fin 9 → Fin (k.val + 1 + g0.toNat + gk.toNat) := fun i => Classical.choose (hx_ex i)
      have hx'_spec : ∀ i : Fin 9, eT (x' i) = x i := fun i => Classical.choose_spec (hx_ex i)
      -- Show `eT ⟨idx.val + g0.toNat, _⟩ = e idx` for all `idx : Fin (k.val + 1)`!
      have heT_shift : ∀ idx : Fin (k.val + 1),
          eT ⟨idx.val + g0.toNat, by have := idx.isLt; omega⟩ = e idx := by
        intro idx
        have hmem_e : e idx ∈ T := by
          have hm : e idx ∈ S := Finset.orderEmbOfFin_mem S hk_eq idx
          dsimp [T]; split_ifs <;> simp [hm]
        have hrange : e idx ∈ Set.range eT := by rw [Finset.range_orderEmbOfFin]; exact hmem_e
        rcases hrange with ⟨tid, htid⟩
        have hlt_T : (T.filter (· < e idx)).card = tid.val := by
          rw [← htid]; exact card_filter_lt_orderEmbOfFin T hT_card tid
        have hlt_S : (S.filter (· < e idx)).card = idx.val :=
          card_filter_lt_orderEmbOfFin S hk_eq idx
        have hT_filt : (T.filter (· < e idx)).card = (S.filter (· < e idx)).card + g0.toNat := by
          have hne_top : ∀ t : Fin (n + 1), t = ⟨n, by omega⟩ → ¬ t < e idx := by
            intro t ht hlt; subst ht; have := (e idx).isLt; exact absurd hlt (not_lt.mpr (Fin.is_le _))
          cases hg0 : g0
          · have hfeq : T.filter (· < e idx) = S.filter (· < e idx) := by
              ext t; simp only [Finset.mem_filter, T, hg0, Bool.false_eq_true, ↓reduceIte]
              cases hgk : gk
              · simp only [hgk, Bool.false_eq_true, ↓reduceIte, Finset.union_empty]
              · simp only [hgk, ↓reduceIte, Finset.union_singleton, Finset.mem_insert]
                constructor
                · rintro ⟨rfl | ht, hlt⟩; exact absurd hlt (hne_top _ rfl); exact ⟨ht, hlt⟩
                · rintro ⟨ht, hlt⟩; exact ⟨Or.inr ht, hlt⟩
            rw [hfeq]; simp
          · have h0not : (0 : Fin (n + 1)) ∉ S := of_decide_eq_true hg0
            have h0lt : (0 : Fin (n + 1)) < e idx :=
              lt_of_le_of_ne (Fin.zero_le _) (fun h => h0not (h ▸ Finset.orderEmbOfFin_mem S hk_eq idx))
            have hfeq : T.filter (· < e idx) = insert 0 (S.filter (· < e idx)) := by
              ext t; simp only [Finset.mem_filter, Finset.mem_insert, T, hg0, ↓reduceIte]
              split_ifs <;> simp only [Finset.union_empty, Finset.union_singleton, Finset.mem_insert]
              · constructor
                · rintro ⟨rfl | rfl | ht, hlt⟩
                  · exact absurd hlt (hne_top _ rfl)
                  · exact Or.inl rfl
                  · exact Or.inr ⟨ht, hlt⟩
                · rintro (rfl | ⟨ht, hlt⟩)
                  · exact ⟨Or.inr (Or.inl rfl), h0lt⟩
                  · exact ⟨Or.inr (Or.inr ht), hlt⟩
              · constructor
                · rintro ⟨rfl | ht, hlt⟩; exact Or.inl rfl; exact Or.inr ⟨ht, hlt⟩
                · rintro (rfl | ⟨ht, hlt⟩); exact ⟨Or.inl rfl, h0lt⟩; exact ⟨Or.inr ht, hlt⟩
            rw [hfeq, Finset.card_insert_of_notMem (fun h => h0not (Finset.mem_filter.mp h).1)]
            simp
        have htid_eq : tid = ⟨idx.val + g0.toNat, by have := idx.isLt; omega⟩ := by
          ext; dsimp; omega
        rw [← htid_eq, htid]
      refine ⟨x', ?_, ?_⟩
      · intro i heq
        apply hna_x i
        rw [← hx'_spec, ← hx'_spec, heq]
      · intro j
        apply eT.injective
        rw [median3_mono eT.strictMono.monotone, hx'_spec, hx'_spec, hx'_spec, heT_shift, hp_spec]
        exact congrFun hmed_x j
    let U : Finset (Fin (n + 1)) := S.filter (fun t => 0 < t.val ∧ t.val < n)
    have hU_sub : U ⊆ Ioo_fin := fun t ht =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ t, (Finset.mem_filter.mp ht).2⟩
    have hS_recon : (if P.g0 then U else insert 0 U) ∪ (if P.gk then ∅ else {⟨n, by omega⟩}) = S := by
      ext t
      have ht_le : t.val ≤ n := Nat.lt_succ_iff.mp t.isLt
      cases hg0 : g0 <;> cases hgk : gk
      · have h0in : (0 : Fin (n + 1)) ∈ S := by by_contra hm; exact absurd (decide_eq_true hm) (by simp [g0, hg0])
        have hnin : (⟨n, by omega⟩ : Fin (n + 1)) ∈ S := by by_contra hm; exact absurd (decide_eq_true hm) (by simp [gk, hgk])
        simp only [P, hg0, hgk, Bool.false_eq_true, ↓reduceIte, Finset.union_singleton, Finset.mem_insert, U, Finset.mem_filter]
        constructor
        · rintro (rfl | rfl | ⟨ht, _⟩); exact hnin; exact h0in; exact ht
        · intro ht
          by_cases h0 : t.val = 0
          · exact Or.inr (Or.inl (Fin.ext h0))
          · by_cases hnn : t.val = n
            · exact Or.inl (Fin.ext hnn)
            · exact Or.inr (Or.inr ⟨ht, by omega, by omega⟩)
      · have h0in : (0 : Fin (n + 1)) ∈ S := by by_contra hm; exact absurd (decide_eq_true hm) (by simp [g0, hg0])
        have hnnot : (⟨n, by omega⟩ : Fin (n + 1)) ∉ S := of_decide_eq_true hgk
        simp only [P, hg0, hgk, Bool.false_eq_true, ↓reduceIte, Finset.union_empty, Finset.mem_insert, U, Finset.mem_filter]
        constructor
        · rintro (rfl | ⟨ht, _⟩); exact h0in; exact ht
        · intro ht
          by_cases h0 : t.val = 0
          · exact Or.inl (Fin.ext h0)
          · have hnn : t.val ≠ n := fun h => hnnot ((Fin.ext h : t = ⟨n, by omega⟩) ▸ ht)
            exact Or.inr ⟨ht, by omega, by omega⟩
      · have h0not : (0 : Fin (n + 1)) ∉ S := of_decide_eq_true hg0
        have hnin : (⟨n, by omega⟩ : Fin (n + 1)) ∈ S := by by_contra hm; exact absurd (decide_eq_true hm) (by simp [gk, hgk])
        simp only [P, hg0, hgk, Bool.false_eq_true, ↓reduceIte, Finset.union_singleton, Finset.mem_insert, U, Finset.mem_filter]
        constructor
        · rintro (rfl | ⟨ht, _⟩); exact hnin; exact ht
        · intro ht
          by_cases hnn : t.val = n
          · exact Or.inl (Fin.ext hnn)
          · have h0 : t.val ≠ 0 := fun h => h0not ((Fin.ext h : t = 0) ▸ ht)
            exact Or.inr ⟨ht, by omega, by omega⟩
      · have h0not : (0 : Fin (n + 1)) ∉ S := of_decide_eq_true hg0
        have hnnot : (⟨n, by omega⟩ : Fin (n + 1)) ∉ S := of_decide_eq_true hgk
        simp only [P, hg0, hgk, ↓reduceIte, Finset.union_empty, U, Finset.mem_filter]
        constructor
        · rintro ⟨ht, _⟩; exact ht
        · intro ht
          have h0 : t.val ≠ 0 := fun h => h0not ((Fin.ext h : t = 0) ▸ ht)
          have hnn : t.val ≠ n := fun h => hnnot ((Fin.ext h : t = ⟨n, by omega⟩) ▸ ht)
          exact ⟨ht, by omega, by omega⟩
    have hU_card : U.card = P.rank.val := by
      have h0U : (0 : Fin (n + 1)) ∉ U := fun h => by have := (Finset.mem_filter.mp h).2; dsimp at this; omega
      have hnU : (⟨n, by omega⟩ : Fin (n + 1)) ∉ U := fun h => by have := (Finset.mem_filter.mp h).2; dsimp at this; omega
      have h0n : (0 : Fin (n + 1)) ≠ ⟨n, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have hc := congrArg Finset.card hS_recon
      rw [hk_eq] at hc
      have hge2 : 2 ≤ k.val + 1 + g0.toNat + gk.toNat := by
        by_cases hk0 : k.val = 0
        · have ⟨h1, h2⟩ := hk0_ends hk0; simp [hk0, h1, h2]
        · omega
      cases hg0 : g0 <;> cases hgk : gk <;>
        simp only [P, Pat.rank, hg0, hgk, ↓reduceIte, Bool.false_eq_true, Finset.union_empty,
          Finset.union_singleton, Finset.card_insert_of_notMem, h0U, hnU,
          Finset.mem_insert, h0n.symm, or_self, not_false_eq_true,
          Bool.toNat_true, Bool.toNat_false] at hc hge2 ⊢ <;> omega
    have hmem_rhs : (⟨P, U⟩ : Σ _ : Pat, Finset (Fin (n + 1))) ∈ RHS := by
      rw [Finset.mem_sigma]
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ P, hPreal⟩,
             Finset.mem_powersetCard.mpr ⟨hU_sub, hU_card⟩⟩
    have hfrom_eq : fromPair ⟨P, U⟩ = y := by
      funext j
      dsimp only [fromPair]
      let S' : Finset (Fin (n + 1)) :=
        (if P.g0 then U else insert 0 U) ∪ (if P.gk then ∅ else {⟨n, by omega⟩})
      have hS'_eq : S' = S := hS_recon
      have hS'_card : S'.card = P.k.val + 1 := by rw [hS'_eq]; exact hk_eq
      rw [dif_pos hS'_card]
      have haux : ∀ (A B : Finset (Fin (n + 1))) (h : A = B)
          (hA : A.card = P.k.val + 1) (hB : B.card = P.k.val + 1) (idx : Fin (P.k.val + 1)),
          A.orderEmbOfFin hA idx = B.orderEmbOfFin hB idx := by
        rintro A _ rfl _ _ _; rfl
      rw [haux S' S hS'_eq hS'_card hk_eq (P.p j)]
      exact hp_spec j
    exact ⟨⟨P, U⟩, hmem_rhs, hfrom_eq⟩
  exact (Finset.card_bij (fun Q _ => fromPair Q) hfrom_mem hfrom_inj (fun y hy => let ⟨Q, hQ, heq⟩ := hfrom_surj y hy; ⟨Q, hQ, heq⟩)).symm

/-!
## Part 2: Exact `O(1)` Bitwise DFA Soundness for `medArray n`
-/

private structure DState where
  v : ℕ
  blo : Bool
  bhi : Bool
  clo : ℕ
  chi : ℕ
  ulo : ℕ
  uhi : ℕ
  deriving DecidableEq

private def unpackState (x : ℕ) : DState :=
  ⟨x &&& 15, ((x >>> 4) &&& 1) == 1, ((x >>> 5) &&& 1) == 1,
   (x >>> 6) &&& 511, (x >>> 15) &&& 511, (x >>> 24) &&& 511, (x >>> 33) &&& 511⟩

private def unpackNxt (M : ℕ) (row v : ℕ) : Option (Fin M) :=
  let code := (row >>> (10 * v)) &&& 1023
  if h : 0 < code ∧ code - 1 < M then some ⟨code - 1, h.2⟩ else none

private def hasBit (m a : ℕ) : Bool := ((m >>> a) &&& 1) == 1

private def maskLo (v : ℕ) : ℕ := (1 <<< v) - 1
private def maskHi (n v : ℕ) : ℕ := ((1 <<< (n + 1)) - 1) ^^^ ((1 <<< (v + 1)) - 1)

private def initO1 (n v : ℕ) : Option DState :=
  let lo := maskLo v
  let hi := maskHi n v
  let blo := decide (0 < v) && decide (v < n)
  let bhi := decide (v < n) && decide (0 < v)
  let clo := lo
  let chi := hi
  let ulo := if v < n then lo else 0
  let uhi := if 0 < v then hi else 0
  if blo || bhi || clo != 0 || chi != 0 || ulo != 0 || uhi != 0 then
    some ⟨v, blo, bhi, clo, chi, ulo, uhi⟩
  else none

private def stepO1 (n : ℕ) (st : DState) (v : ℕ) : Option DState :=
  let v0 := st.v
  let lo := maskLo v
  let hi := maskHi n v
  let ge := hi ||| (1 <<< v)
  let le := lo ||| (1 <<< v)
  let cset := st.clo ||| st.chi
  let lo0 := maskLo v0
  let hi0 := maskHi n v0
  let am_lt := (if st.blo then 1 <<< v0 else 0) ||| st.uhi
  let am_gt := (if st.bhi then 1 <<< v0 else 0) ||| st.ulo
  let av := if v == v0 then cset else if v < v0 then am_lt else am_gt
  let n_blo := decide (0 < v) && ((av &&& hi) != 0)
  let n_bhi := decide (v < n) && ((av &&& lo) != 0)
  let n_clo :=
    (if v0 < v && ((cset &&& ge) != 0) then 1 <<< v0 else 0) |||
    (if (am_lt &&& ge) != 0 then lo &&& lo0 else 0) |||
    (if (am_gt &&& ge) != 0 then lo &&& hi0 else 0)
  let n_chi :=
    (if v < v0 && ((cset &&& le) != 0) then 1 <<< v0 else 0) |||
    (if (am_lt &&& le) != 0 then hi &&& lo0 else 0) |||
    (if (am_gt &&& le) != 0 then hi &&& hi0 else 0)
  let n_ulo :=
    if v < n then
      (if v0 < v && ((cset &&& (1 <<< v)) != 0) then 1 <<< v0 else 0) |||
      (if (am_lt &&& (1 <<< v)) != 0 then lo &&& lo0 else 0) |||
      (if (am_gt &&& (1 <<< v)) != 0 then lo &&& hi0 else 0)
    else 0
  let n_uhi :=
    if 0 < v then
      (if v < v0 && ((cset &&& (1 <<< v)) != 0) then 1 <<< v0 else 0) |||
      (if (am_lt &&& (1 <<< v)) != 0 then hi &&& lo0 else 0) |||
      (if (am_gt &&& (1 <<< v)) != 0 then hi &&& hi0 else 0)
    else 0
  if n_blo || n_bhi || n_clo != 0 || n_chi != 0 || n_ulo != 0 || n_uhi != 0 then
    some ⟨v, n_blo, n_bhi, n_clo, n_chi, n_ulo, n_uhi⟩
  else none

private lemma hasBit_eq_testBit (m a : ℕ) : hasBit m a = m.testBit a := by
  unfold hasBit
  rw [Nat.testBit, Nat.and_one_is_mod]
  cases h : (m >>> a) % 2 with
  | zero => simp [h]
  | succ k =>
    have hlt : (m >>> a) % 2 < 2 := Nat.mod_lt _ (by omega)
    have hk : k = 0 := by omega
    subst hk; simp [h]

private lemma testBit_maskLo (v a : ℕ) : (maskLo v).testBit a = decide (a < v) := by
  unfold maskLo
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

private lemma testBit_maskHi (n v a : ℕ) (hv : v ≤ n) :
    (maskHi n v).testBit a = decide (v < a ∧ a ≤ n) := by
  unfold maskHi
  rw [Nat.testBit_xor, Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul,
      Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
  by_cases h1 : a < n + 1 <;> by_cases h2 : a < v + 1
  · simp [h1, h2, show ¬ (v < a ∧ a ≤ n) by omega]
  · simp [h1, h2, show v < a ∧ a ≤ n by omega]
  · omega
  · simp [h1, h2, show ¬ (v < a ∧ a ≤ n) by omega]

private lemma and_ne_zero_iff (x y : ℕ) :
    ((x &&& y) != 0) = true ↔ ∃ a : ℕ, x.testBit a = true ∧ y.testBit a = true := by
  simp only [bne_iff_ne, ne_eq]
  constructor
  · intro h
    by_contra hall
    apply h
    apply Nat.eq_of_testBit_eq
    intro a
    rw [Nat.testBit_and, Nat.zero_testBit]
    cases hx : x.testBit a <;> cases hy : y.testBit a <;> simp
    exact hall ⟨a, hx, hy⟩
  · rintro ⟨a, hx, hy⟩ h0
    have := congrArg (fun z => z.testBit a) h0
    rw [Nat.testBit_and, Nat.zero_testBit, hx, hy] at this
    simp at this

private def InState (st : DState) (a b : ℕ) : Prop :=
  (a = st.v ∧ ((st.blo = true ∧ b < st.v) ∨ (st.bhi = true ∧ st.v < b))) ∨
  (b = st.v ∧ (st.clo.testBit a = true ∨ st.chi.testBit a = true)) ∨
  (st.ulo.testBit a = true ∧ st.v < b) ∨
  (st.uhi.testBit a = true ∧ b < st.v)

private def WF (n : ℕ) (st : DState) : Prop :=
  st.v ≤ n ∧
  (st.blo = true → 0 < st.v) ∧
  (st.bhi = true → st.v < n) ∧
  (∀ a, st.clo.testBit a = true → a < st.v) ∧
  (∀ a, st.chi.testBit a = true → st.v < a ∧ a ≤ n) ∧
  (∀ a, st.ulo.testBit a = true → a < st.v ∧ st.v < n) ∧
  (∀ a, st.uhi.testBit a = true → st.v < a ∧ a ≤ n ∧ 0 < st.v)

private lemma inState_ne {n : ℕ} {st : DState} (hwf : WF n st) {a b : ℕ}
    (h : InState st a b) : a ≠ b := by
  rcases h with ⟨rfl, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨rfl, h | h⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · omega
  · omega
  · have := hwf.2.2.2.1 a h; omega
  · have := hwf.2.2.2.2.1 a h; omega
  · have := hwf.2.2.2.2.2.1 a h1; omega
  · have := hwf.2.2.2.2.2.2 a h1; omega

private lemma inState_nonempty_iff {n : ℕ} {st : DState} (hwf : WF n st) :
    (st.blo || st.bhi || st.clo != 0 || st.chi != 0 || st.ulo != 0 || st.uhi != 0) = true ↔
      ∃ a b : ℕ, a ≤ n ∧ b ≤ n ∧ InState st a b := by
  have hne0 : ∀ m : ℕ, (m != 0) = true ↔ ∃ a, m.testBit a = true := by
    intro m; simp only [bne_iff_ne, ne_eq]
    constructor
    · intro h; by_contra hall; apply h; apply Nat.eq_of_testBit_eq; intro a
      rw [Nat.zero_testBit]; cases hm : m.testBit a; rfl; exact absurd ⟨a, hm⟩ hall
    · rintro ⟨a, ha⟩ h0; have := congrArg (fun z => z.testBit a) h0; rw [Nat.zero_testBit, ha] at this; simp at this
  simp only [Bool.or_eq_true, hne0]
  constructor
  · rintro (((((h | h) | ⟨a, ha⟩) | ⟨a, ha⟩) | ⟨a, ha⟩) | ⟨a, ha⟩)
    · exact ⟨st.v, 0, hwf.1, Nat.zero_le n, Or.inl ⟨rfl, Or.inl ⟨h, hwf.2.1 h⟩⟩⟩
    · exact ⟨st.v, n, hwf.1, le_rfl, Or.inl ⟨rfl, Or.inr ⟨h, hwf.2.2.1 h⟩⟩⟩
    · have := hwf.2.2.2.1 a ha; have := hwf.1
      exact ⟨a, st.v, by omega, hwf.1, Or.inr (Or.inl ⟨rfl, Or.inl ha⟩)⟩
    · have := hwf.2.2.2.2.1 a ha
      exact ⟨a, st.v, this.2, hwf.1, Or.inr (Or.inl ⟨rfl, Or.inr ha⟩)⟩
    · have := hwf.2.2.2.2.2.1 a ha
      exact ⟨a, n, by omega, le_rfl, Or.inr (Or.inr (Or.inl ⟨ha, this.2⟩))⟩
    · have := hwf.2.2.2.2.2.2 a ha
      exact ⟨a, 0, this.2.1, Nat.zero_le n, Or.inr (Or.inr (Or.inr ⟨ha, this.2.2⟩))⟩
  · rintro ⟨a, b, _, _, h⟩
    rcases h with ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩ | ⟨_, h1 | h1⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h1))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨a, h1⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨a, h1⟩))
    · exact Or.inl (Or.inr ⟨a, h1⟩)
    · exact Or.inr ⟨a, h1⟩

private lemma median3_eq_iff (a b c v : ℕ) (hab : a ≠ b) (hbc : b ≠ c) :
    median3 a b c = v ↔
      (b = v ∧ ((c < v ∧ v < a) ∨ (v < c ∧ a < v))) ∨
      (c = v ∧ ((b < v ∧ v ≤ a) ∨ (v < b ∧ a ≤ v))) ∨
      (a = v ∧ ((b < v ∧ v < c) ∨ (c < v ∧ v < b))) := by
  unfold median3
  simp only [min_def, max_def]
  split_ifs <;> omega

private lemma initO1_spec (n v : ℕ) (hv : v ≤ n) :
    (∀ st, initO1 n v = some st → WF n st ∧
      ∀ b c : ℕ, b ≤ n → c ≤ n →
        (InState st b c ↔ b ≠ c ∧ ∃ a ≤ n, a ≠ b ∧ median3 a b c = v)) ∧
    (initO1 n v = none → ¬ ∃ a b c : ℕ, a ≤ n ∧ b ≤ n ∧ c ≤ n ∧ a ≠ b ∧ b ≠ c ∧ median3 a b c = v) := by
  let st0 : DState := ⟨v, decide (0 < v) && decide (v < n), decide (v < n) && decide (0 < v),
    maskLo v, maskHi n v, if v < n then maskLo v else 0, if 0 < v then maskHi n v else 0⟩
  have hwf0 : WF n st0 := by
    refine ⟨hv, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [st0]; omega
    · simp [st0]; omega
    · intro a ha; simp [st0, testBit_maskLo] at ha; exact ha
    · intro a ha; simp [st0, testBit_maskHi n v a hv] at ha; exact ha
    · intro a ha; dsimp [st0] at ha; split_ifs at ha with h
      · simp [testBit_maskLo] at ha; exact ⟨ha, h⟩
      · simp at ha
    · intro a ha; dsimp [st0] at ha; split_ifs at ha with h
      · simp [testBit_maskHi n v a hv] at ha; exact ⟨ha.1, ha.2, h⟩
      · simp at ha
  have hiff0 : ∀ b c : ℕ, b ≤ n → c ≤ n →
      (InState st0 b c ↔ b ≠ c ∧ ∃ a ≤ n, a ≠ b ∧ median3 a b c = v) := by
    intro b c hb hc
    constructor
    · intro h
      have hbc : b ≠ c := inState_ne hwf0 h
      refine ⟨hbc, ?_⟩
      rcases h with ⟨hbv, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨hcv, h1 | h1⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · dsimp [st0] at hbv h1 h2; simp at h1
        exact ⟨n, le_rfl, by omega, (median3_eq_iff n b c v (by omega) hbc).mpr (Or.inl ⟨hbv, Or.inl ⟨h2, h1.2⟩⟩)⟩
      · dsimp [st0] at hbv h1 h2; simp at h1
        exact ⟨0, Nat.zero_le n, by omega, (median3_eq_iff 0 b c v (by omega) hbc).mpr (Or.inl ⟨hbv, Or.inr ⟨h2, h1.2⟩⟩)⟩
      · dsimp [st0] at hcv h1; rw [testBit_maskLo, decide_eq_true_eq] at h1
        exact ⟨v, hv, by omega, (median3_eq_iff v b c v (by omega) hbc).mpr (Or.inr (Or.inl ⟨hcv, Or.inl ⟨h1, le_rfl⟩⟩))⟩
      · dsimp [st0] at hcv h1; rw [testBit_maskHi n v b hv, decide_eq_true_eq] at h1
        exact ⟨v, hv, by omega, (median3_eq_iff v b c v (by omega) hbc).mpr (Or.inr (Or.inl ⟨hcv, Or.inr ⟨h1.1, le_rfl⟩⟩))⟩
      · dsimp [st0] at h1 h2; split_ifs at h1 with hlt
        · rw [testBit_maskLo, decide_eq_true_eq] at h1
          exact ⟨v, hv, by omega, (median3_eq_iff v b c v (by omega) hbc).mpr (Or.inr (Or.inr ⟨rfl, Or.inl ⟨h1, h2⟩⟩))⟩
        · simp at h1
      · dsimp [st0] at h1 h2; split_ifs at h1 with hgt
        · rw [testBit_maskHi n v b hv, decide_eq_true_eq] at h1
          exact ⟨v, hv, by omega, (median3_eq_iff v b c v (by omega) hbc).mpr (Or.inr (Or.inr ⟨rfl, Or.inr ⟨h2, h1.1⟩⟩))⟩
        · simp at h1
    · rintro ⟨hbc, a, ha, hab, hmed⟩
      rw [median3_eq_iff a b c v hab hbc] at hmed
      rcases hmed with ⟨hbv, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨hcv, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨hav, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact Or.inl ⟨hbv, Or.inl ⟨by simp [st0]; omega, h1⟩⟩
      · exact Or.inl ⟨hbv, Or.inr ⟨by simp [st0]; omega, h1⟩⟩
      · exact Or.inr (Or.inl ⟨hcv, Or.inl (by dsimp [st0]; rw [testBit_maskLo]; simp [h1])⟩)
      · exact Or.inr (Or.inl ⟨hcv, Or.inr (by dsimp [st0]; rw [testBit_maskHi n v b hv]; simp [h1, hb])⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by dsimp [st0]; rw [if_pos (by omega), testBit_maskLo]; simp [h1], h2⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by dsimp [st0]; rw [if_pos (by omega), testBit_maskHi n v b hv]; simp [h2, hb], h1⟩))
  have hinit : initO1 n v =
      if st0.blo || st0.bhi || st0.clo != 0 || st0.chi != 0 || st0.ulo != 0 || st0.uhi != 0 then some st0 else none := rfl
  rw [hinit]
  split_ifs with hne
  · refine ⟨fun st h => ?_, fun h => by simp at h⟩
    injection h with h; subst h
    exact ⟨hwf0, hiff0⟩
  · refine ⟨fun st h => by simp at h, fun _ => ?_⟩
    rintro ⟨a, b, c, ha, hb, hc, hab, hbc, hmed⟩
    have hin : InState st0 b c := (hiff0 b c hb hc).mpr ⟨hbc, a, ha, hab, hmed⟩
    exact hne ((inState_nonempty_iff hwf0).mpr ⟨b, c, hb, hc, hin⟩)

private lemma stepO1_spec (n : ℕ) (st : DState) (hwf : WF n st) (v : ℕ) (hv : v ≤ n) :
    (∀ st', stepO1 n st v = some st' → WF n st' ∧
      (st'.blo || st'.bhi || st'.clo != 0 || st'.chi != 0 || st'.ulo != 0 || st'.uhi != 0) = true ∧
      ∀ b c : ℕ, b ≤ n → c ≤ n →
        (InState st' b c ↔ b ≠ c ∧ ∃ a ≤ n, InState st a b ∧ median3 a b c = v)) ∧
    (stepO1 n st v = none → ¬ ∃ a b c : ℕ, a ≤ n ∧ b ≤ n ∧ c ≤ n ∧ InState st a b ∧ b ≠ c ∧ median3 a b c = v) := by
  let v0 := st.v
  let lo := maskLo v
  let hi := maskHi n v
  let ge := hi ||| (1 <<< v)
  let le := lo ||| (1 <<< v)
  let cset := st.clo ||| st.chi
  let lo0 := maskLo v0
  let hi0 := maskHi n v0
  let am_lt := (if st.blo then 1 <<< v0 else 0) ||| st.uhi
  let am_gt := (if st.bhi then 1 <<< v0 else 0) ||| st.ulo
  let av := if v == v0 then cset else if v < v0 then am_lt else am_gt
  have hav_spec : ∀ b a : ℕ, b ≤ n →
      ((if b == v0 then cset else if b < v0 then am_lt else am_gt).testBit a = true ↔
        a ≤ n ∧ InState st a b) := by
    intro b a hb
    have htb_shift : ∀ u x : ℕ, (1 <<< u).testBit x = decide (u = x) := by
      intro u x; rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    by_cases hbv : b = v0
    · subst hbv
      simp only [beq_self_eq_true, ↓reduceIte, cset, Nat.testBit_lor, Bool.or_eq_true]
      constructor
      · rintro (h | h)
        · have := hwf.2.2.2.1 a h; exact ⟨by omega, Or.inr (Or.inl ⟨rfl, Or.inl h⟩)⟩
        · have := hwf.2.2.2.2.1 a h; exact ⟨this.2, Or.inr (Or.inl ⟨rfl, Or.inr h⟩)⟩
      · rintro ⟨_, h⟩
        rcases h with ⟨h1, ⟨_, h2⟩ | ⟨_, h2⟩⟩ | ⟨_, h⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
        · omega
        · omega
        · exact h
        · omega
        · omega
    · simp only [beq_eq_false_iff_ne.mpr hbv, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : b < v0
      · simp only [hlt, ↓reduceIte, am_lt, Nat.testBit_lor, Bool.or_eq_true]
        constructor
        · rintro (h | h)
          · split_ifs at h with hblo
            · rw [htb_shift, decide_eq_true_eq] at h; subst h
              exact ⟨hwf.1, Or.inl ⟨rfl, Or.inl ⟨hblo, hlt⟩⟩⟩
            · simp at h
          · have := hwf.2.2.2.2.2.2 a h
            exact ⟨this.2.1, Or.inr (Or.inr (Or.inr ⟨h, hlt⟩))⟩
        · rintro ⟨_, h⟩
          rcases h with ⟨rfl, ⟨h1, _⟩ | ⟨_, h2⟩⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
          · left; simp [h1, htb_shift, v0]
          · omega
          · exact absurd h1 hbv
          · omega
          · exact Or.inr h1
      · have hgt : v0 < b := by omega
        simp only [hlt, ↓reduceIte, am_gt, Nat.testBit_lor, Bool.or_eq_true]
        constructor
        · rintro (h | h)
          · split_ifs at h with hbhi
            · rw [htb_shift, decide_eq_true_eq] at h; subst h
              exact ⟨hwf.1, Or.inl ⟨rfl, Or.inr ⟨hbhi, hgt⟩⟩⟩
            · simp at h
          · have := hwf.2.2.2.2.2.1 a h
            exact ⟨by omega, Or.inr (Or.inr (Or.inl ⟨h, hgt⟩))⟩
        · rintro ⟨_, h⟩
          rcases h with ⟨rfl, ⟨_, h2⟩ | ⟨h1, _⟩⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
          · omega
          · left; simp [h1, htb_shift, v0]
          · exact absurd h1 hbv
          · exact Or.inr h1
          · omega
  have hge_tb : ∀ a, ge.testBit a = decide (v ≤ a ∧ a ≤ n) := by
    intro a; simp only [ge, hi, Nat.testBit_lor, testBit_maskHi n v a hv, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    by_cases h1 : v < a ∧ a ≤ n
    · simp [h1, show v ≤ a ∧ a ≤ n by omega]
    · by_cases h2 : v = a
      · simp [h1, h2, show v ≤ a ∧ a ≤ n by omega]
      · simp [h1, h2, show ¬ (v ≤ a ∧ a ≤ n) by omega]
  have hle_tb : ∀ a, le.testBit a = decide (a ≤ v) := by
    intro a; simp only [le, lo, Nat.testBit_lor, testBit_maskLo, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    by_cases h1 : a < v
    · simp [h1, show a ≤ v by omega]
    · by_cases h2 : v = a
      · simp [h1, h2, show a ≤ v by omega]
      · simp [h1, h2, show ¬ (a ≤ v) by omega]
  have hbit_v : ∀ a, (1 <<< v).testBit a = decide (v = a) := by
    intro a; rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  let n_blo := decide (0 < v) && ((av &&& hi) != 0)
  let n_bhi := decide (v < n) && ((av &&& lo) != 0)
  let n_clo :=
    (if v0 < v && ((cset &&& ge) != 0) then 1 <<< v0 else 0) |||
    (if (am_lt &&& ge) != 0 then lo &&& lo0 else 0) |||
    (if (am_gt &&& ge) != 0 then lo &&& hi0 else 0)
  let n_chi :=
    (if v < v0 && ((cset &&& le) != 0) then 1 <<< v0 else 0) |||
    (if (am_lt &&& le) != 0 then hi &&& lo0 else 0) |||
    (if (am_gt &&& le) != 0 then hi &&& hi0 else 0)
  let n_ulo :=
    if v < n then
      (if v0 < v && ((cset &&& (1 <<< v)) != 0) then 1 <<< v0 else 0) |||
      (if (am_lt &&& (1 <<< v)) != 0 then lo &&& lo0 else 0) |||
      (if (am_gt &&& (1 <<< v)) != 0 then lo &&& hi0 else 0)
    else 0
  let n_uhi :=
    if 0 < v then
      (if v < v0 && ((cset &&& (1 <<< v)) != 0) then 1 <<< v0 else 0) |||
      (if (am_lt &&& (1 <<< v)) != 0 then hi &&& lo0 else 0) |||
      (if (am_gt &&& (1 <<< v)) != 0 then hi &&& hi0 else 0)
    else 0
  let st' : DState := ⟨v, n_blo, n_bhi, n_clo, n_chi, n_ulo, n_uhi⟩
  have hclo_tb : ∀ b, n_clo.testBit b = true ↔ b < v ∧ ∃ a ≤ n, v ≤ a ∧ InState st a b := by
    intro b
    have htb_shift : ∀ u x : ℕ, (1 <<< u).testBit x = decide (u = x) := by
      intro u x; rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    simp only [n_clo, Nat.testBit_lor, Bool.or_eq_true]
    constructor
    · rintro ((h | h) | h)
      · split_ifs at h with h1
        · rw [htb_shift, decide_eq_true_eq] at h; subst h
          simp only [Bool.and_eq_true, decide_eq_true_eq, and_ne_zero_iff] at h1
          obtain ⟨a, ha1, ha2⟩ := h1.2
          rw [hge_tb, decide_eq_true_eq] at ha2
          have hin := (hav_spec v0 a hwf.1).mp (by simpa using ha1)
          exact ⟨h1.1, a, hin.1, ha2.1, hin.2⟩
        · simp at h
      · split_ifs at h with h1
        · rw [Nat.testBit_and, Bool.and_eq_true, testBit_maskLo, testBit_maskLo, decide_eq_true_eq, decide_eq_true_eq] at h
          rw [and_ne_zero_iff] at h1
          obtain ⟨a, ha1, ha2⟩ := h1
          rw [hge_tb, decide_eq_true_eq] at ha2
          have hin := (hav_spec b a (by omega)).mp (by simp [show b ≠ v0 by omega, h.2, ha1])
          exact ⟨h.1, a, hin.1, ha2.1, hin.2⟩
        · simp at h
      · split_ifs at h with h1
        · rw [Nat.testBit_and, Bool.and_eq_true, testBit_maskLo, testBit_maskHi n v0 b hwf.1, decide_eq_true_eq, decide_eq_true_eq] at h
          rw [and_ne_zero_iff] at h1
          obtain ⟨a, ha1, ha2⟩ := h1
          rw [hge_tb, decide_eq_true_eq] at ha2
          have hin := (hav_spec b a h.2.2).mp (by simp [show b ≠ v0 by omega, show ¬ b < v0 by omega, ha1])
          exact ⟨h.1, a, hin.1, ha2.1, hin.2⟩
        · simp at h
    · rintro ⟨hbv, a, ha, hva, hin⟩
      have ha_tb := (hav_spec b a (by omega)).mpr ⟨ha, hin⟩
      have hage : ge.testBit a = true := by rw [hge_tb]; simp [hva, ha]
      by_cases hbv0 : b = v0
      · subst hbv0
        simp only [beq_self_eq_true, ↓reduceIte] at ha_tb
        left; left
        rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq, and_ne_zero_iff]; exact ⟨hbv, a, ha_tb, hage⟩), htb_shift]; simp
      · by_cases hlt0 : b < v0
        · simp only [beq_eq_false_iff_ne.mpr hbv0, Bool.false_eq_true, ↓reduceIte, hlt0] at ha_tb
          left; right
          rw [if_pos ((and_ne_zero_iff _ _).mpr ⟨a, ha_tb, hage⟩), Nat.testBit_and, testBit_maskLo, testBit_maskLo]
          simp [hbv, hlt0]
        · simp only [beq_eq_false_iff_ne.mpr hbv0, Bool.false_eq_true, ↓reduceIte, hlt0] at ha_tb
          right
          rw [if_pos ((and_ne_zero_iff _ _).mpr ⟨a, ha_tb, hage⟩), Nat.testBit_and, testBit_maskLo, testBit_maskHi n v0 b hwf.1]
          simp [hbv, show v0 < b by omega, show b ≤ n by omega]
  have hchi_tb : ∀ b, n_chi.testBit b = true ↔ v < b ∧ b ≤ n ∧ ∃ a ≤ n, a ≤ v ∧ InState st a b := by
    intro b
    have htb_shift : ∀ u x : ℕ, (1 <<< u).testBit x = decide (u = x) := by
      intro u x; rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    simp only [n_chi, Nat.testBit_lor, Bool.or_eq_true]
    constructor
    · rintro ((h | h) | h)
      · split_ifs at h with h1
        · rw [htb_shift, decide_eq_true_eq] at h; subst h
          simp only [Bool.and_eq_true, decide_eq_true_eq, and_ne_zero_iff] at h1
          obtain ⟨a, ha1, ha2⟩ := h1.2
          rw [hle_tb, decide_eq_true_eq] at ha2
          have hin := (hav_spec v0 a hwf.1).mp (by simpa using ha1)
          exact ⟨h1.1, hwf.1, a, hin.1, ha2, hin.2⟩
        · simp at h
      · split_ifs at h with h1
        · rw [Nat.testBit_and, Bool.and_eq_true, testBit_maskHi n v b hv, testBit_maskLo, decide_eq_true_eq, decide_eq_true_eq] at h
          rw [and_ne_zero_iff] at h1
          obtain ⟨a, ha1, ha2⟩ := h1
          rw [hle_tb, decide_eq_true_eq] at ha2
          have hin := (hav_spec b a h.1.2).mp (by simp [show b ≠ v0 by omega, h.2, ha1])
          exact ⟨h.1.1, h.1.2, a, hin.1, ha2, hin.2⟩
        · simp at h
      · split_ifs at h with h1
        · rw [Nat.testBit_and, Bool.and_eq_true, testBit_maskHi n v b hv, testBit_maskHi n v0 b hwf.1, decide_eq_true_eq, decide_eq_true_eq] at h
          rw [and_ne_zero_iff] at h1
          obtain ⟨a, ha1, ha2⟩ := h1
          rw [hle_tb, decide_eq_true_eq] at ha2
          have hin := (hav_spec b a h.1.2).mp (by simp [show b ≠ v0 by omega, show ¬ b < v0 by omega, ha1])
          exact ⟨h.1.1, h.1.2, a, hin.1, ha2, hin.2⟩
        · simp at h
    · rintro ⟨hvb, hbn, a, ha, hav, hin⟩
      have ha_tb := (hav_spec b a hbn).mpr ⟨ha, hin⟩
      have hale : le.testBit a = true := by rw [hle_tb]; simp [hav]
      by_cases hbv0 : b = v0
      · subst hbv0
        simp only [beq_self_eq_true, ↓reduceIte] at ha_tb
        left; left
        rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq, and_ne_zero_iff]; exact ⟨hvb, a, ha_tb, hale⟩), htb_shift]; simp
      · by_cases hlt0 : b < v0
        · simp only [beq_eq_false_iff_ne.mpr hbv0, Bool.false_eq_true, ↓reduceIte, hlt0] at ha_tb
          left; right
          rw [if_pos ((and_ne_zero_iff _ _).mpr ⟨a, ha_tb, hale⟩), Nat.testBit_and, testBit_maskHi n v b hv, testBit_maskLo]
          simp [hvb, hbn, hlt0]
        · simp only [beq_eq_false_iff_ne.mpr hbv0, Bool.false_eq_true, ↓reduceIte, hlt0] at ha_tb
          right
          rw [if_pos ((and_ne_zero_iff _ _).mpr ⟨a, ha_tb, hale⟩), Nat.testBit_and, testBit_maskHi n v b hv, testBit_maskHi n v0 b hwf.1]
          simp [hvb, hbn, show v0 < b by omega]
  have hulo_tb : ∀ b, n_ulo.testBit b = true ↔ b < v ∧ v < n ∧ InState st v b := by
    intro b
    have htb_shift : ∀ u x : ℕ, (1 <<< u).testBit x = decide (u = x) := by
      intro u x; rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    dsimp only [n_ulo]
    by_cases hvn : v < n
    · rw [if_pos hvn]
      simp only [Nat.testBit_lor, Bool.or_eq_true]
      constructor
      · rintro ((h | h) | h)
        · split_ifs at h with h1
          · rw [htb_shift, decide_eq_true_eq] at h; subst h
            simp only [Bool.and_eq_true, decide_eq_true_eq, and_ne_zero_iff] at h1
            obtain ⟨a, ha1, ha2⟩ := h1.2
            rw [hbit_v, decide_eq_true_eq] at ha2; subst ha2
            exact ⟨h1.1, hvn, ((hav_spec v0 v hwf.1).mp (by simpa using ha1)).2⟩
          · simp at h
        · split_ifs at h with h1
          · rw [Nat.testBit_and, Bool.and_eq_true, testBit_maskLo, testBit_maskLo, decide_eq_true_eq, decide_eq_true_eq] at h
            rw [and_ne_zero_iff] at h1
            obtain ⟨a, ha1, ha2⟩ := h1
            rw [hbit_v, decide_eq_true_eq] at ha2; subst ha2
            exact ⟨h.1, hvn, ((hav_spec b v (by omega)).mp (by simp [show b ≠ v0 by omega, h.2, ha1])).2⟩
          · simp at h
        · split_ifs at h with h1
          · rw [Nat.testBit_and, Bool.and_eq_true, testBit_maskLo, testBit_maskHi n v0 b hwf.1, decide_eq_true_eq, decide_eq_true_eq] at h
            rw [and_ne_zero_iff] at h1
            obtain ⟨a, ha1, ha2⟩ := h1
            rw [hbit_v, decide_eq_true_eq] at ha2; subst ha2
            exact ⟨h.1, hvn, ((hav_spec b v h.2.2).mp (by simp [show b ≠ v0 by omega, show ¬ b < v0 by omega, ha1])).2⟩
          · simp at h
      · rintro ⟨hbv, _, hin⟩
        have ha_tb := (hav_spec b v (by omega)).mpr ⟨hv, hin⟩
        have hbv1 : (1 <<< v).testBit v = true := by rw [hbit_v]; simp
        by_cases hbv0 : b = v0
        · subst hbv0
          simp only [beq_self_eq_true, ↓reduceIte] at ha_tb
          left; left; rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq, and_ne_zero_iff]; exact ⟨hbv, v, ha_tb, hbv1⟩), htb_shift]; simp
        · by_cases hlt0 : b < v0
          · simp only [beq_eq_false_iff_ne.mpr hbv0, Bool.false_eq_true, ↓reduceIte, hlt0] at ha_tb
            left; right; rw [if_pos ((and_ne_zero_iff _ _).mpr ⟨v, ha_tb, hbv1⟩), Nat.testBit_and, testBit_maskLo, testBit_maskLo]; simp [hbv, hlt0]
          · simp only [beq_eq_false_iff_ne.mpr hbv0, Bool.false_eq_true, ↓reduceIte, hlt0] at ha_tb
            right; rw [if_pos ((and_ne_zero_iff _ _).mpr ⟨v, ha_tb, hbv1⟩), Nat.testBit_and, testBit_maskLo, testBit_maskHi n v0 b hwf.1]
            simp [hbv, show v0 < b by omega, show b ≤ n by omega]
    · simp [hvn]
  have huhi_tb : ∀ b, n_uhi.testBit b = true ↔ v < b ∧ b ≤ n ∧ 0 < v ∧ InState st v b := by
    intro b
    have htb_shift : ∀ u x : ℕ, (1 <<< u).testBit x = decide (u = x) := by
      intro u x; rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    dsimp only [n_uhi]
    by_cases hv0 : 0 < v
    · rw [if_pos hv0]
      simp only [Nat.testBit_lor, Bool.or_eq_true]
      constructor
      · rintro ((h | h) | h)
        · split_ifs at h with h1
          · rw [htb_shift, decide_eq_true_eq] at h; subst h
            simp only [Bool.and_eq_true, decide_eq_true_eq, and_ne_zero_iff] at h1
            obtain ⟨a, ha1, ha2⟩ := h1.2
            rw [hbit_v, decide_eq_true_eq] at ha2; subst ha2
            exact ⟨h1.1, hwf.1, hv0, ((hav_spec v0 v hwf.1).mp (by simpa using ha1)).2⟩
          · simp at h
        · split_ifs at h with h1
          · rw [Nat.testBit_and, Bool.and_eq_true, testBit_maskHi n v b hv, testBit_maskLo, decide_eq_true_eq, decide_eq_true_eq] at h
            rw [and_ne_zero_iff] at h1
            obtain ⟨a, ha1, ha2⟩ := h1
            rw [hbit_v, decide_eq_true_eq] at ha2; subst ha2
            exact ⟨h.1.1, h.1.2, hv0, ((hav_spec b v h.1.2).mp (by simp [show b ≠ v0 by omega, h.2, ha1])).2⟩
          · simp at h
        · split_ifs at h with h1
          · rw [Nat.testBit_and, Bool.and_eq_true, testBit_maskHi n v b hv, testBit_maskHi n v0 b hwf.1, decide_eq_true_eq, decide_eq_true_eq] at h
            rw [and_ne_zero_iff] at h1
            obtain ⟨a, ha1, ha2⟩ := h1
            rw [hbit_v, decide_eq_true_eq] at ha2; subst ha2
            exact ⟨h.1.1, h.1.2, hv0, ((hav_spec b v h.1.2).mp (by simp [show b ≠ v0 by omega, show ¬ b < v0 by omega, ha1])).2⟩
          · simp at h
      · rintro ⟨hvb, hbn, _, hin⟩
        have ha_tb := (hav_spec b v hbn).mpr ⟨hv, hin⟩
        have hbv1 : (1 <<< v).testBit v = true := by rw [hbit_v]; simp
        by_cases hbv0 : b = v0
        · subst hbv0
          simp only [beq_self_eq_true, ↓reduceIte] at ha_tb
          left; left; rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq, and_ne_zero_iff]; exact ⟨hvb, v, ha_tb, hbv1⟩), htb_shift]; simp
        · by_cases hlt0 : b < v0
          · simp only [beq_eq_false_iff_ne.mpr hbv0, Bool.false_eq_true, ↓reduceIte, hlt0] at ha_tb
            left; right; rw [if_pos ((and_ne_zero_iff _ _).mpr ⟨v, ha_tb, hbv1⟩), Nat.testBit_and, testBit_maskHi n v b hv, testBit_maskLo]; simp [hvb, hbn, hlt0]
          · simp only [beq_eq_false_iff_ne.mpr hbv0, Bool.false_eq_true, ↓reduceIte, hlt0] at ha_tb
            right; rw [if_pos ((and_ne_zero_iff _ _).mpr ⟨v, ha_tb, hbv1⟩), Nat.testBit_and, testBit_maskHi n v b hv, testBit_maskHi n v0 b hwf.1]
            simp [hvb, hbn, show v0 < b by omega]
    · simp [hv0]
  have hwf' : WF n st' := by
    refine ⟨hv, fun h => by simp [st', n_blo] at h; exact h.1,
      fun h => by simp [st', n_bhi] at h; exact h.1,
      fun a ha => ((hclo_tb a).mp ha).1,
      fun a ha => ⟨((hchi_tb a).mp ha).1, ((hchi_tb a).mp ha).2.1⟩,
      fun a ha => ⟨((hulo_tb a).mp ha).1, ((hulo_tb a).mp ha).2.1⟩,
      fun a ha => ⟨((huhi_tb a).mp ha).1, ((huhi_tb a).mp ha).2.1, ((huhi_tb a).mp ha).2.2.1⟩⟩
  have hblo_iff : n_blo = true ↔ 0 < v ∧ ∃ a ≤ n, v < a ∧ InState st a v := by
    simp only [n_blo, Bool.and_eq_true, decide_eq_true_eq, and_ne_zero_iff]
    constructor
    · rintro ⟨h1, a, ha1, ha2⟩
      rw [testBit_maskHi n v a hv, decide_eq_true_eq] at ha2
      have hin := (hav_spec v a hv).mp ha1
      exact ⟨h1, a, hin.1, ha2.1, hin.2⟩
    · rintro ⟨h1, a, ha, hva, hin⟩
      exact ⟨h1, a, (hav_spec v a hv).mpr ⟨ha, hin⟩, by rw [testBit_maskHi n v a hv]; simp [hva, ha]⟩
  have hbhi_iff : n_bhi = true ↔ v < n ∧ ∃ a ≤ n, a < v ∧ InState st a v := by
    simp only [n_bhi, Bool.and_eq_true, decide_eq_true_eq, and_ne_zero_iff]
    constructor
    · rintro ⟨h1, a, ha1, ha2⟩
      rw [testBit_maskLo, decide_eq_true_eq] at ha2
      have hin := (hav_spec v a hv).mp ha1
      exact ⟨h1, a, hin.1, ha2, hin.2⟩
    · rintro ⟨h1, a, ha, hav, hin⟩
      exact ⟨h1, a, (hav_spec v a hv).mpr ⟨ha, hin⟩, by rw [testBit_maskLo]; simp [hav]⟩
  have hiff' : ∀ b c : ℕ, b ≤ n → c ≤ n →
      (InState st' b c ↔ b ≠ c ∧ ∃ a ≤ n, InState st a b ∧ median3 a b c = v) := by
    intro b c hb hc
    constructor
    · intro h
      have hbc : b ≠ c := inState_ne hwf' h
      refine ⟨hbc, ?_⟩
      rcases h with ⟨hbv, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨hcv, h1 | h1⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · dsimp [st'] at hbv h1 h2
        obtain ⟨_, a, ha, hva, hin⟩ := hblo_iff.mp h1
        have hab : a ≠ b := inState_ne hwf (by rw [hbv]; exact hin)
        exact ⟨a, ha, by rw [hbv]; exact hin, (median3_eq_iff a b c v hab hbc).mpr (Or.inl ⟨hbv, Or.inl ⟨h2, hva⟩⟩)⟩
      · dsimp [st'] at hbv h1 h2
        obtain ⟨_, a, ha, hav, hin⟩ := hbhi_iff.mp h1
        have hab : a ≠ b := inState_ne hwf (by rw [hbv]; exact hin)
        exact ⟨a, ha, by rw [hbv]; exact hin, (median3_eq_iff a b c v hab hbc).mpr (Or.inl ⟨hbv, Or.inr ⟨h2, hav⟩⟩)⟩
      · dsimp [st'] at hcv h1
        obtain ⟨hbv, a, ha, hva, hin⟩ := (hclo_tb b).mp h1
        have hab : a ≠ b := inState_ne hwf hin
        exact ⟨a, ha, hin, (median3_eq_iff a b c v hab hbc).mpr (Or.inr (Or.inl ⟨hcv, Or.inl ⟨hbv, hva⟩⟩))⟩
      · dsimp [st'] at hcv h1
        obtain ⟨hvb, _, a, ha, hav, hin⟩ := (hchi_tb b).mp h1
        have hab : a ≠ b := inState_ne hwf hin
        exact ⟨a, ha, hin, (median3_eq_iff a b c v hab hbc).mpr (Or.inr (Or.inl ⟨hcv, Or.inr ⟨hvb, hav⟩⟩))⟩
      · dsimp [st'] at h1 h2
        obtain ⟨hbv, _, hin⟩ := (hulo_tb b).mp h1
        have hab : v ≠ b := inState_ne hwf hin
        exact ⟨v, hv, hin, (median3_eq_iff v b c v hab hbc).mpr (Or.inr (Or.inr ⟨rfl, Or.inl ⟨hbv, h2⟩⟩))⟩
      · dsimp [st'] at h1 h2
        obtain ⟨hvb, _, _, hin⟩ := (huhi_tb b).mp h1
        have hab : v ≠ b := inState_ne hwf hin
        exact ⟨v, hv, hin, (median3_eq_iff v b c v hab hbc).mpr (Or.inr (Or.inr ⟨rfl, Or.inr ⟨h2, hvb⟩⟩))⟩
    · rintro ⟨hbc, a, ha, hin, hmed⟩
      rw [median3_eq_iff a b c v (inState_ne hwf hin) hbc] at hmed
      rcases hmed with ⟨hbv, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨hcv, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨hav, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact Or.inl ⟨hbv, Or.inl ⟨hblo_iff.mpr ⟨by omega, a, ha, h2, by rwa [← hbv]⟩, h1⟩⟩
      · exact Or.inl ⟨hbv, Or.inr ⟨hbhi_iff.mpr ⟨by omega, a, ha, h2, by rwa [← hbv]⟩, h1⟩⟩
      · exact Or.inr (Or.inl ⟨hcv, Or.inl ((hclo_tb b).mpr ⟨h1, a, ha, h2, hin⟩)⟩)
      · exact Or.inr (Or.inl ⟨hcv, Or.inr ((hchi_tb b).mpr ⟨h1, hb, a, ha, h2, hin⟩)⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨(hulo_tb b).mpr ⟨h1, by omega, by rwa [← hav]⟩, h2⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨(huhi_tb b).mpr ⟨h2, hb, by omega, by rwa [← hav]⟩, h1⟩))
  have hstep : stepO1 n st v =
      if st'.blo || st'.bhi || st'.clo != 0 || st'.chi != 0 || st'.ulo != 0 || st'.uhi != 0 then some st' else none := rfl
  rw [hstep]
  split_ifs with hne
  · refine ⟨fun s h => ?_, fun h => by simp at h⟩
    injection h with h; subst h
    exact ⟨hwf', hne, hiff'⟩
  · refine ⟨fun s h => by simp at h, fun _ => ?_⟩
    rintro ⟨a, b, c, ha, hb, hc, hin, hbc, hmed⟩
    have hin' : InState st' b c := (hiff' b c hb hc).mpr ⟨hbc, a, ha, hin, hmed⟩
    exact hne ((inState_nonempty_iff hwf').mpr ⟨b, c, hb, hc, hin'⟩)

private def runDFA (n : ℕ) (y : Fin 7 → Fin (n + 1)) : Option DState :=
  (initO1 n (y 0).val).bind fun s1 =>
  (stepO1 n s1 (y 1).val).bind fun s2 =>
  (stepO1 n s2 (y 2).val).bind fun s3 =>
  (stepO1 n s3 (y 3).val).bind fun s4 =>
  (stepO1 n s4 (y 4).val).bind fun s5 =>
  (stepO1 n s5 (y 5).val).bind fun s6 =>
  stepO1 n s6 (y 6).val

private lemma inReal_iff_runDFA (n : ℕ) (y : Fin 7 → Fin (n + 1)) :
    inReal n y ↔ (runDFA n y).isSome = true := by
  -- Express `inReal n y` via `x0..x8 : ℕ ≤ n` and trace step-by-step with `initO1_spec` and `stepO1_spec`!
  have hreal_nat : inReal n y ↔
      ∃ x : Fin 9 → ℕ, (∀ i, x i ≤ n) ∧
        (∀ i : Fin 8, x ⟨i.val, by omega⟩ ≠ x ⟨i.val + 1, by omega⟩) ∧
        (∀ j : Fin 7, median3 (x ⟨j.val, by omega⟩) (x ⟨j.val + 1, by omega⟩) (x ⟨j.val + 2, by omega⟩) = (y j).val) := by
    constructor
    · rintro ⟨x, hna, hmed⟩
      refine ⟨fun i => (x i).val, fun i => Nat.lt_succ_iff.mp (x i).isLt,
        fun i h => hna i (Fin.ext h), fun j => ?_⟩
      have hmj := congrArg Fin.val (congrFun hmed j)
      simp only [medArray] at hmj
      rw [← hmj]
      exact (median3_mono (f := Fin.val) (fun a b (h : a ≤ b) => h) (x ⟨j.val, by omega⟩) (x ⟨j.val + 1, by omega⟩) (x ⟨j.val + 2, by omega⟩)).symm
    · rintro ⟨x, hle, hna, hmed⟩
      refine ⟨fun i => ⟨x i, Nat.lt_succ_of_le (hle i)⟩,
        fun i h => hna i (congrArg Fin.val h), ?_⟩
      funext j
      simp only [medArray]
      apply Fin.ext
      rw [← hmed j]
      exact median3_mono (f := Fin.val) (fun a b (h : a ≤ b) => h) _ _ _
  rw [hreal_nat]
  have hstep_chain : ∀ (k : ℕ) (hk : k ≤ 5) (st : DState) (hwf : WF n st),
      (∃ x : Fin (k + 3) → ℕ, (∀ i, x i ≤ n) ∧
        InState st (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) ∧
        (∀ i : Fin (k + 1), x ⟨i.val + 1, by omega⟩ ≠ x ⟨i.val + 2, by omega⟩) ∧
        (∀ j : Fin (k + 1), median3 (x ⟨j.val, by omega⟩) (x ⟨j.val + 1, by omega⟩) (x ⟨j.val + 2, by omega⟩) = (y ⟨6 - k + j.val, by omega⟩).val)) ↔
      (match k with
       | 0 => stepO1 n st (y ⟨6, by omega⟩).val
       | 1 => (stepO1 n st (y ⟨5, by omega⟩).val).bind (fun s => stepO1 n s (y ⟨6, by omega⟩).val)
       | 2 => (stepO1 n st (y ⟨4, by omega⟩).val).bind fun s1 => (stepO1 n s1 (y ⟨5, by omega⟩).val).bind fun s2 => stepO1 n s2 (y ⟨6, by omega⟩).val
       | 3 => (stepO1 n st (y ⟨3, by omega⟩).val).bind fun s1 => (stepO1 n s1 (y ⟨4, by omega⟩).val).bind fun s2 => (stepO1 n s2 (y ⟨5, by omega⟩).val).bind fun s3 => stepO1 n s3 (y ⟨6, by omega⟩).val
       | 4 => (stepO1 n st (y ⟨2, by omega⟩).val).bind fun s1 => (stepO1 n s1 (y ⟨3, by omega⟩).val).bind fun s2 => (stepO1 n s2 (y ⟨4, by omega⟩).val).bind fun s3 => (stepO1 n s3 (y ⟨5, by omega⟩).val).bind fun s4 => stepO1 n s4 (y ⟨6, by omega⟩).val
       | 5 => (stepO1 n st (y ⟨1, by omega⟩).val).bind fun s1 => (stepO1 n s1 (y ⟨2, by omega⟩).val).bind fun s2 => (stepO1 n s2 (y ⟨3, by omega⟩).val).bind fun s3 => (stepO1 n s3 (y ⟨4, by omega⟩).val).bind fun s4 => (stepO1 n s4 (y ⟨5, by omega⟩).val).bind fun s5 => stepO1 n s5 (y ⟨6, by omega⟩).val
       | _ => none).isSome = true := by
    intro k
    induction k with
    | zero =>
      intro _ st hwf
      have hsp := stepO1_spec n st hwf (y ⟨6, by omega⟩).val (Nat.lt_succ_iff.mp (y ⟨6, by omega⟩).isLt)
      cases hs : stepO1 n st (y ⟨6, by omega⟩).val with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, iff_false]
        rintro ⟨x, hle, hin, hna, hmed⟩
        exact hsp.2 hs ⟨x 0, x 1, x 2, hle 0, hle 1, hle 2, hin, hna 0, hmed 0⟩
      | some st' =>
        simp only [Option.isSome_some, iff_true]
        have ⟨hwf', hne, hiff'⟩ := hsp.1 st' hs
        obtain ⟨b, c, hb, hc, hin'⟩ := (inState_nonempty_iff hwf').mp hne
        obtain ⟨hbc, a, ha, hin, hmed⟩ := (hiff' b c hb hc).mp hin'
        refine ⟨![a, b, c], ?_, hin, ?_, ?_⟩
        · intro i; fin_cases i <;> assumption
        · intro i; fin_cases i; exact hbc
        · intro j; fin_cases j; exact hmed
    | succ k ih =>
      intro hk st hwf
      have hsp := stepO1_spec n st hwf (y ⟨6 - (k + 1), by omega⟩).val (Nat.lt_succ_iff.mp (y ⟨6 - (k + 1), by omega⟩).isLt)
      have hbind_eq :
          (match k + 1 with
           | 0 => stepO1 n st (y ⟨6, by omega⟩).val
           | 1 => (stepO1 n st (y ⟨5, by omega⟩).val).bind (fun s => stepO1 n s (y ⟨6, by omega⟩).val)
           | 2 => (stepO1 n st (y ⟨4, by omega⟩).val).bind fun s1 => (stepO1 n s1 (y ⟨5, by omega⟩).val).bind fun s2 => stepO1 n s2 (y ⟨6, by omega⟩).val
           | 3 => (stepO1 n st (y ⟨3, by omega⟩).val).bind fun s1 => (stepO1 n s1 (y ⟨4, by omega⟩).val).bind fun s2 => (stepO1 n s2 (y ⟨5, by omega⟩).val).bind fun s3 => stepO1 n s3 (y ⟨6, by omega⟩).val
           | 4 => (stepO1 n st (y ⟨2, by omega⟩).val).bind fun s1 => (stepO1 n s1 (y ⟨3, by omega⟩).val).bind fun s2 => (stepO1 n s2 (y ⟨4, by omega⟩).val).bind fun s3 => (stepO1 n s3 (y ⟨5, by omega⟩).val).bind fun s4 => stepO1 n s4 (y ⟨6, by omega⟩).val
           | 5 => (stepO1 n st (y ⟨1, by omega⟩).val).bind fun s1 => (stepO1 n s1 (y ⟨2, by omega⟩).val).bind fun s2 => (stepO1 n s2 (y ⟨3, by omega⟩).val).bind fun s3 => (stepO1 n s3 (y ⟨4, by omega⟩).val).bind fun s4 => (stepO1 n s4 (y ⟨5, by omega⟩).val).bind fun s5 => stepO1 n s5 (y ⟨6, by omega⟩).val
           | _ => none) =
          (stepO1 n st (y ⟨6 - (k + 1), by omega⟩).val).bind fun st' =>
            match k with
            | 0 => stepO1 n st' (y ⟨6, by omega⟩).val
            | 1 => (stepO1 n st' (y ⟨5, by omega⟩).val).bind (fun s => stepO1 n s (y ⟨6, by omega⟩).val)
            | 2 => (stepO1 n st' (y ⟨4, by omega⟩).val).bind fun s1 => (stepO1 n s1 (y ⟨5, by omega⟩).val).bind fun s2 => stepO1 n s2 (y ⟨6, by omega⟩).val
            | 3 => (stepO1 n st' (y ⟨3, by omega⟩).val).bind fun s1 => (stepO1 n s1 (y ⟨4, by omega⟩).val).bind fun s2 => (stepO1 n s2 (y ⟨5, by omega⟩).val).bind fun s3 => stepO1 n s3 (y ⟨6, by omega⟩).val
            | 4 => (stepO1 n st' (y ⟨2, by omega⟩).val).bind fun s1 => (stepO1 n s1 (y ⟨3, by omega⟩).val).bind fun s2 => (stepO1 n s2 (y ⟨4, by omega⟩).val).bind fun s3 => (stepO1 n s3 (y ⟨5, by omega⟩).val).bind fun s4 => stepO1 n s4 (y ⟨6, by omega⟩).val
            | 5 => (stepO1 n st' (y ⟨1, by omega⟩).val).bind fun s1 => (stepO1 n s1 (y ⟨2, by omega⟩).val).bind fun s2 => (stepO1 n s2 (y ⟨3, by omega⟩).val).bind fun s3 => (stepO1 n s3 (y ⟨4, by omega⟩).val).bind fun s4 => (stepO1 n s4 (y ⟨5, by omega⟩).val).bind fun s5 => stepO1 n s5 (y ⟨6, by omega⟩).val
            | _ => none := by
        have hk4 : k ≤ 4 := by omega
        interval_cases k <;> rfl
      rw [hbind_eq]
      cases hs : stepO1 n st (y ⟨6 - (k + 1), by omega⟩).val with
      | none =>
        simp only [Option.bind_none, Option.isSome_none, Bool.false_eq_true, iff_false]
        rintro ⟨x, hle, hin, hna, hmed⟩
        exact hsp.2 hs ⟨x ⟨0, by omega⟩, x ⟨1, by omega⟩, x ⟨2, by omega⟩,
          hle ⟨0, by omega⟩, hle ⟨1, by omega⟩, hle ⟨2, by omega⟩,
          hin, hna ⟨0, by omega⟩, hmed ⟨0, by omega⟩⟩
      | some st' =>
        simp only [Option.bind_some]
        have ⟨hwf', _, hiff'⟩ := hsp.1 st' hs
        rw [← ih (by omega) st' hwf']
        constructor
        · rintro ⟨x, hle, hin, hna, hmed⟩
          refine ⟨fun i => x ⟨i.val + 1, by omega⟩, fun i => hle _, ?_, fun i => hna ⟨i.val + 1, by omega⟩, fun j => ?_⟩
          · exact (hiff' (x ⟨1, by omega⟩) (x ⟨2, by omega⟩) (hle _) (hle _)).mpr
              ⟨hna ⟨0, by omega⟩, x ⟨0, by omega⟩, hle _, hin, hmed ⟨0, by omega⟩⟩
          · have hm := hmed ⟨j.val + 1, by omega⟩
            have hidx : (⟨6 - (k + 1) + (j.val + 1), by omega⟩ : Fin 7) = ⟨6 - k + j.val, by omega⟩ := by
              ext; dsimp; omega
            rw [← hidx]; exact hm
        · rintro ⟨x', hle', hin', hna', hmed'⟩
          obtain ⟨hbc, a, ha, hin, hmed0⟩ := (hiff' (x' ⟨0, by omega⟩) (x' ⟨1, by omega⟩) (hle' _) (hle' _)).mp hin'
          let x : Fin (k + 1 + 3) → ℕ := fun i => if h0 : i.val = 0 then a else x' ⟨i.val - 1, by omega⟩
          have hx_zero : ∀ (h0 : 0 < k + 1 + 3), x ⟨0, h0⟩ = a := fun h0 => by
            dsimp only [x]; rw [dif_pos rfl]
          have hx_pos : ∀ (r : ℕ) (hr : r < k + 1 + 3) (hpos : 0 < r), x ⟨r, hr⟩ = x' ⟨r - 1, by omega⟩ := fun r hr hpos => by
            dsimp only [x]; rw [dif_neg (by omega)]
          refine ⟨x, fun i => by dsimp [x]; split_ifs; exact ha; exact hle' _, ?_, ?_, ?_⟩
          · rw [hx_zero, hx_pos 1 _ (by omega)]; exact hin
          · intro i
            rw [hx_pos (i.val + 1) _ (by omega), hx_pos (i.val + 2) _ (by omega)]
            by_cases hi0 : i.val = 0
            · have h1 : (⟨i.val + 1 - 1, by omega⟩ : Fin (k + 3)) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
              have h2 : (⟨i.val + 2 - 1, by omega⟩ : Fin (k + 3)) = ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [h1, h2]; exact hbc
            · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hi0
              have h1 : (⟨i.val + 1 - 1, by omega⟩ : Fin (k + 3)) = ⟨m + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              have h2 : (⟨i.val + 2 - 1, by omega⟩ : Fin (k + 3)) = ⟨m + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [h1, h2]; exact hna' ⟨m, by omega⟩
          · intro j
            by_cases hj0 : j.val = 0
            · have hj_0 : (⟨j.val, by omega⟩ : Fin (k + 1 + 3)) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hj_0, hx_zero, hx_pos (j.val + 1) _ (by omega), hx_pos (j.val + 2) _ (by omega)]
              have h1 : (⟨6 - (k + 1) + j.val, by omega⟩ : Fin 7) = ⟨6 - (k + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
              have h2 : (⟨j.val + 1 - 1, by omega⟩ : Fin (k + 3)) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
              have h3 : (⟨j.val + 2 - 1, by omega⟩ : Fin (k + 3)) = ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [h1, h2, h3]; exact hmed0
            · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hj0
              rw [hx_pos j.val _ (by omega), hx_pos (j.val + 1) _ (by omega), hx_pos (j.val + 2) _ (by omega)]
              have h1 : (⟨6 - (k + 1) + j.val, by omega⟩ : Fin 7) = ⟨6 - k + m, by omega⟩ := Fin.ext (by dsimp only; omega)
              have h2 : (⟨j.val - 1, by omega⟩ : Fin (k + 3)) = ⟨m, by omega⟩ := Fin.ext (by dsimp only; omega)
              have h3 : (⟨j.val + 1 - 1, by omega⟩ : Fin (k + 3)) = ⟨m + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              have h4 : (⟨j.val + 2 - 1, by omega⟩ : Fin (k + 3)) = ⟨m + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [h1, h2, h3, h4]; exact hmed' ⟨m, by omega⟩
  -- Finally connect `initO1 n (y 0).val` with `hstep_chain 5`!
  unfold runDFA
  have hin0 := initO1_spec n (y 0).val (Nat.lt_succ_iff.mp (y 0).isLt)
  cases hs0 : initO1 n (y 0).val with
  | none =>
    simp only [Option.bind_none, Option.isSome_none, Bool.false_eq_true, iff_false]
    rintro ⟨x, hle, hna, hmed⟩
    exact hin0.2 hs0 ⟨x 0, x 1, x 2, hle 0, hle 1, hle 2, hna 0, hna 1, hmed 0⟩
  | some s1 =>
    simp only [Option.bind_some]
    have ⟨hwf1, hiff1⟩ := hin0.1 s1 hs0
    have hch :
        (∃ x : Fin 8 → ℕ, (∀ i, x i ≤ n) ∧
          InState s1 (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) ∧
          (∀ i : Fin 6, x ⟨i.val + 1, by omega⟩ ≠ x ⟨i.val + 2, by omega⟩) ∧
          (∀ j : Fin 6, median3 (x ⟨j.val, by omega⟩) (x ⟨j.val + 1, by omega⟩) (x ⟨j.val + 2, by omega⟩) = (y ⟨6 - 5 + j.val, by omega⟩).val)) ↔
        ((stepO1 n s1 (y 1).val).bind fun s2 =>
          (stepO1 n s2 (y 2).val).bind fun s3 =>
          (stepO1 n s3 (y 3).val).bind fun s4 =>
          (stepO1 n s4 (y 4).val).bind fun s5 =>
          (stepO1 n s5 (y 5).val).bind fun s6 =>
          stepO1 n s6 (y 6).val).isSome = true :=
      hstep_chain 5 (by omega) s1 hwf1
    rw [← hch]
    constructor
    · rintro ⟨x, hle, hna, hmed⟩
      refine ⟨fun i => x ⟨i.val + 1, by omega⟩, fun i => hle _, ?_, fun i => hna ⟨i.val + 2, by omega⟩, fun j => ?_⟩
      · exact (hiff1 (x 1) (x 2) (hle 1) (hle 2)).mpr ⟨hna 1, x 0, hle 0, hna 0, hmed 0⟩
      · have hm := hmed ⟨j.val + 1, by omega⟩
        have hidx : (⟨j.val + 1, by omega⟩ : Fin 7) = ⟨6 - 5 + j.val, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [← hidx]; exact hm
    · rintro ⟨x', hle', hin', hna', hmed'⟩
      obtain ⟨h12, x0, hx0, h01, hmed0⟩ := (hiff1 (x' 0) (x' 1) (hle' 0) (hle' 1)).mp hin'
      let x : Fin 9 → ℕ := fun i => if h0 : i.val = 0 then x0 else x' ⟨i.val - 1, by omega⟩
      refine ⟨x, fun i => by dsimp [x]; split_ifs; exact hx0; exact hle' _, ?_, ?_⟩
      · intro i
        by_cases hi0 : i.val = 0
        · have hi_0 : (⟨i.val, by omega⟩ : Fin 9) = 0 := Fin.ext (by dsimp; omega)
          have hi_1 : (⟨i.val + 1, by omega⟩ : Fin 9) = 1 := Fin.ext (by dsimp; omega)
          rw [hi_0, hi_1]; simpa [x] using h01
        · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hi0
          by_cases hm0 : m = 0
          · subst hm0
            have hi_0 : (⟨i.val, by omega⟩ : Fin 9) = 1 := Fin.ext (by dsimp; omega)
            have hi_1 : (⟨i.val + 1, by omega⟩ : Fin 9) = 2 := Fin.ext (by dsimp; omega)
            rw [hi_0, hi_1]; simpa [x] using h12
          · obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm0
            have hi_0 : (⟨i.val, by omega⟩ : Fin 9) = ⟨m' + 2, by omega⟩ := Fin.ext (by dsimp; omega)
            have hi_1 : (⟨i.val + 1, by omega⟩ : Fin 9) = ⟨m' + 3, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hi_0, hi_1]; simpa [x] using hna' ⟨m', by omega⟩
      · intro j
        by_cases hj0 : j.val = 0
        · have hj_0 : (⟨j.val, by omega⟩ : Fin 9) = 0 := Fin.ext (by dsimp; omega)
          have hj_1 : (⟨j.val + 1, by omega⟩ : Fin 9) = 1 := Fin.ext (by dsimp; omega)
          have hj_2 : (⟨j.val + 2, by omega⟩ : Fin 9) = 2 := Fin.ext (by dsimp; omega)
          have h0j : j = 0 := Fin.ext hj0
          rw [hj_0, hj_1, hj_2, h0j]; simpa [x] using hmed0
        · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hj0
          have hj_0 : (⟨j.val, by omega⟩ : Fin 9) = ⟨m + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hj_1 : (⟨j.val + 1, by omega⟩ : Fin 9) = ⟨m + 2, by omega⟩ := Fin.ext (by dsimp; omega)
          have hj_2 : (⟨j.val + 2, by omega⟩ : Fin 9) = ⟨m + 3, by omega⟩ := Fin.ext (by dsimp; omega)
          have h1 : y j = y ⟨6 - 5 + m, by omega⟩ := congrArg y (Fin.ext (by dsimp; omega))
          rw [hj_0, hj_1, hj_2, h1]; simpa [x] using hmed' ⟨m, by omega⟩

/-- Generic theorem connecting a verified finite closed DFA `(st, init, nxt, w1..w6)` to `a n`. -/
private lemma a_eq_dfa_sum (n M : ℕ)
    (st : Fin M → DState)
    (init : Fin (n + 1) → Option (Fin M))
    (nxt : Fin M → Fin (n + 1) → Option (Fin M))
    (w1 w2 w3 w4 w5 w6 : Fin M → ℕ)
    (hinit : ∀ v : Fin (n + 1), initO1 n v.val = (init v).map st)
    (hstep : ∀ s : Fin M, ∀ v : Fin (n + 1), stepO1 n (st s) v.val = (nxt s v).map st)
    (hw1 : ∀ s : Fin M, w1 s = ∑ v : Fin (n + 1), if (nxt s v).isSome then 1 else 0)
    (hw2 : ∀ s : Fin M, w2 s = ∑ v : Fin (n + 1), Option.elim (nxt s v) 0 w1)
    (hw3 : ∀ s : Fin M, w3 s = ∑ v : Fin (n + 1), Option.elim (nxt s v) 0 w2)
    (hw4 : ∀ s : Fin M, w4 s = ∑ v : Fin (n + 1), Option.elim (nxt s v) 0 w3)
    (hw5 : ∀ s : Fin M, w5 s = ∑ v : Fin (n + 1), Option.elim (nxt s v) 0 w4)
    (hw6 : ∀ s : Fin M, w6 s = ∑ v : Fin (n + 1), Option.elim (nxt s v) 0 w5) :
    a n = ∑ v : Fin (n + 1), Option.elim (init v) 0 w6 := by
  have ha_card : a n = ((Finset.univ : Finset (Fin 7 → Fin (n + 1))).filter (fun y => (runDFA n y).isSome = true)).card := by
    unfold a
    congr 1
    ext y
    rw [Finset.mem_filter, mem_img_iff, inReal_iff_runDFA]
    simp
  rw [ha_card, Finset.card_filter]
  -- Evaluate the sum over `y : Fin 7 → Fin (n + 1)` coordinate-by-coordinate using Fubini!
  let e7 : (Fin 7 → Fin (n + 1)) ≃
      Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) :=
    { toFun := fun y => (y 0, y 1, y 2, y 3, y 4, y 5, y 6)
      invFun := fun t => ![t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2]
      left_inv := fun y => by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _, _, _, _, _⟩ => rfl }
  rw [← Equiv.sum_comp e7.symm]
  simp only [e7, Equiv.symm_apply_apply, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v0 _ => ?_
  have hr : ∀ v1 v2 v3 v4 v5 v6 : Fin (n + 1),
      runDFA n ![v0, v1, v2, v3, v4, v5, v6] =
      ((init v0).bind fun s1 => (nxt s1 v1).bind fun s2 => (nxt s2 v2).bind fun s3 =>
        (nxt s3 v3).bind fun s4 => (nxt s4 v4).bind fun s5 => (nxt s5 v5).bind fun s6 =>
        nxt s6 v6).map st := by
    intro v1 v2 v3 v4 v5 v6
    unfold runDFA
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hinit]
    cases init v0 with
    | none => rfl
    | some s1 =>
      simp only [Option.map_some, Option.bind_some, hstep]
      cases nxt s1 v1 with
      | none => rfl
      | some s2 =>
        simp only [Option.map_some, Option.bind_some, hstep]
        cases nxt s2 v2 with
        | none => rfl
        | some s3 =>
          simp only [Option.map_some, Option.bind_some, hstep]
          cases nxt s3 v3 with
          | none => rfl
          | some s4 =>
            simp only [Option.map_some, Option.bind_some, hstep]
            cases nxt s4 v4 with
            | none => rfl
            | some s5 =>
              simp only [Option.map_some, Option.bind_some, hstep]
              cases nxt s5 v5 with
              | none => rfl
              | some s6 =>
                simp only [Option.map_some, Option.bind_some, hstep]
  simp_rw [hr, Option.isSome_map]
  rcases Option.eq_none_or_eq_some (init v0) with h0 | ⟨s1, h0⟩
  · simp [h0]
  · simp only [h0, Option.bind_some, Option.elim_some, hw6 s1]
    refine Finset.sum_congr rfl fun v1 _ => ?_
    rcases Option.eq_none_or_eq_some (nxt s1 v1) with h1 | ⟨s2, h1⟩
    · simp [h1]
    · simp only [h1, Option.bind_some, Option.elim_some, hw5 s2]
      refine Finset.sum_congr rfl fun v2 _ => ?_
      rcases Option.eq_none_or_eq_some (nxt s2 v2) with h2 | ⟨s3, h2⟩
      · simp [h2]
      · simp only [h2, Option.bind_some, Option.elim_some, hw4 s3]
        refine Finset.sum_congr rfl fun v3 _ => ?_
        rcases Option.eq_none_or_eq_some (nxt s3 v3) with h3 | ⟨s4, h3⟩
        · simp [h3]
        · simp only [h3, Option.bind_some, Option.elim_some, hw3 s4]
          refine Finset.sum_congr rfl fun v4 _ => ?_
          rcases Option.eq_none_or_eq_some (nxt s4 v4) with h4 | ⟨s5, h4⟩
          · simp [h4]
          · simp only [h4, Option.bind_some, Option.elim_some, hw2 s5]
            refine Finset.sum_congr rfl fun v5 _ => ?_
            rcases Option.eq_none_or_eq_some (nxt s5 v5) with h5 | ⟨s6, h5⟩
            · simp [h5]
            · simp only [h5, Option.bind_some, Option.elim_some, hw1 s6]

/-!
## Part 3: Verified DFA evaluations `a 1 = 2, ..., a 8 = 597477`
-/

private def st_1 (s : Fin 2) : DState := unpackState (if s.val < 1 then 65536 else 65)
private def init_1 (v : Fin 2) : Option (Fin 2) := (if v.val < 1 then some ⟨0, by decide⟩ else some ⟨1, by decide⟩)
private def nxt_1 (s : Fin 2) (v : Fin 2) : Option (Fin 2) := unpackNxt 2 (if s.val < 1 then 2048 else 1) v.val
private def wp_1 (s : Fin 2) : ℕ := (if s.val < 1 then 1267651809155201938729997434881 else 1267651809155201938729997434881)
private def w_1_1 (s : Fin 2) : ℕ := (wp_1 s >>> 0) &&& 1048575
private def w_1_2 (s : Fin 2) : ℕ := (wp_1 s >>> 20) &&& 1048575
private def w_1_3 (s : Fin 2) : ℕ := (wp_1 s >>> 40) &&& 1048575
private def w_1_4 (s : Fin 2) : ℕ := (wp_1 s >>> 60) &&& 1048575
private def w_1_5 (s : Fin 2) : ℕ := (wp_1 s >>> 80) &&& 1048575
private def w_1_6 (s : Fin 2) : ℕ := (wp_1 s >>> 100) &&& 1048575
private lemma init_1_ok : ∀ v : Fin 2, initO1 1 v.val = (init_1 v).map st_1 := by decide
private lemma step_1_ok : ∀ s : Fin 2, ∀ v : Fin 2, stepO1 1 (st_1 s) v.val = (nxt_1 s v).map st_1 := by decide
private lemma w_1_1_ok : ∀ s : Fin 2, w_1_1 s = ∑ v : Fin 2, if (nxt_1 s v).isSome then 1 else 0 := by decide
private lemma w_1_2_ok : ∀ s : Fin 2, w_1_2 s = ∑ v : Fin 2, Option.elim (nxt_1 s v) 0 w_1_1 := by decide
private lemma w_1_3_ok : ∀ s : Fin 2, w_1_3 s = ∑ v : Fin 2, Option.elim (nxt_1 s v) 0 w_1_2 := by decide
private lemma w_1_4_ok : ∀ s : Fin 2, w_1_4 s = ∑ v : Fin 2, Option.elim (nxt_1 s v) 0 w_1_3 := by decide
private lemma w_1_5_ok : ∀ s : Fin 2, w_1_5 s = ∑ v : Fin 2, Option.elim (nxt_1 s v) 0 w_1_4 := by decide
private lemma w_1_6_ok : ∀ s : Fin 2, w_1_6 s = ∑ v : Fin 2, Option.elim (nxt_1 s v) 0 w_1_5 := by decide
private lemma a_1_val : a 1 = 2 := by
  have htot : (∑ v : Fin 2, Option.elim (init_1 v) 0 w_1_6) = 2 := by decide
  rw [← htot]
  exact a_eq_dfa_sum 1 2 st_1 init_1 nxt_1 w_1_1 w_1_2 w_1_3 w_1_4 w_1_5 w_1_6 init_1_ok step_1_ok w_1_1_ok w_1_2_ok w_1_3_ok w_1_4_ok w_1_5_ok w_1_6_ok
private def st_2 (s : Fin 27) : DState := unpackState (if s.val < 13 then (if s.val < 6 then (if s.val < 3 then (if s.val < 1 then 196608 else (if s.val < 2 then 34376646769 else 194)) else (if s.val < 4 then 16777281 else (if s.val < 5 then 66 else 131072))) else (if s.val < 9 then (if s.val < 7 then 34359869441 else (if s.val < 8 then 131105 else 131073)) else (if s.val < 11 then (if s.val < 10 then 65 else 81) else (if s.val < 12 then 34359869457 else 130)))) else (if s.val < 20 then (if s.val < 16 then (if s.val < 14 then 17 else (if s.val < 15 then 65536 else 33)) else (if s.val < 18 then (if s.val < 17 then 16777313 else 16777297) else (if s.val < 19 then 34359869473 else 16908385))) else (if s.val < 23 then (if s.val < 21 then 34359869521 else (if s.val < 22 then 34359869489 else 16777329)) else (if s.val < 25 then (if s.val < 24 then 34376646737 else 34376646753) else (if s.val < 26 then 16908401 else 34359869553)))))
private def init_2 (v : Fin 3) : Option (Fin 27) := (if v.val < 1 then some ⟨0, by decide⟩ else (if v.val < 2 then some ⟨1, by decide⟩ else some ⟨2, by decide⟩))
private def nxt_2 (s : Fin 27) (v : Fin 3) : Option (Fin 27) := unpackNxt 27 (if s.val < 13 then (if s.val < 6 then (if s.val < 3 then (if s.val < 1 then 5246976 else (if s.val < 2 then 3147777 else 7174)) else (if s.val < 4 then 8193 else (if s.val < 5 then 9222 else 5253120))) else (if s.val < 9 then (if s.val < 7 then 3156992 else (if s.val < 8 then 13643776 else 13645824)) else (if s.val < 11 then (if s.val < 10 then 16399 else 17423) else (if s.val < 12 then 3164160 else 7168)))) else (if s.val < 20 then (if s.val < 16 then (if s.val < 14 then 4096 else (if s.val < 15 then 4096 else 7168)) else (if s.val < 18 then (if s.val < 17 then 19457 else 20481) else (if s.val < 19 then 3167232 else 13654017))) else (if s.val < 23 then (if s.val < 21 then 3169295 else (if s.val < 22 then 3170304 else 25601)) else (if s.val < 25 then (if s.val < 24 then 3172353 else 3173377) else (if s.val < 26 then 13633537 else 3147791))))) v.val
private def wp_2 (s : Fin 27) : ℕ := (if s.val < 13 then (if s.val < 6 then (if s.val < 3 then (if s.val < 1 then 55776655424276752405311120211970 else (if s.val < 2 then 133103381932771545774152288829443 else 55776655424276752405311120211970)) else (if s.val < 4 then 60847260243042462160961377665026 else (if s.val < 5 then 40564840967979623132862789713922 else 40564840967979623132862789713922))) else (if s.val < 9 then (if s.val < 7 then 60847260243042462160961377665026 else (if s.val < 8 then 58311956624733211206105502318594 else 35494233731361121223151039021058)) else (if s.val < 11 then (if s.val < 10 then 35494233731361121223151039021058 else 58311956624733211206105502318594) else (if s.val < 12 then 76059074699339591433409708163074 else 32958932530903509498653025763329)))) else (if s.val < 20 then (if s.val < 16 then (if s.val < 14 then 32958932530903509498653025763329 else (if s.val < 15 then 32958932530903509498653025763329 else 32958932530903509498653025763329)) else (if s.val < 18 then (if s.val < 17 then 76059074699339591433409708163074 else 83664983136414552143915840962562) else (if s.val < 19 then 83664983136414552143915840962562 else 101412098793169293140862184718339))) else (if s.val < 23 then (if s.val < 21 then 101412098793169293140862184718339 else (if s.val < 22 then 97609146992483452014867468255234 else 97609146992483452014867468255234)) else (if s.val < 25 then (if s.val < 24 then 125497473495696585062546645450755 else 125497473495696585062546645450755) else (if s.val < 26 then 120426868676929722383192756846595 else 120426868676929722383192756846595)))))
private def w_2_1 (s : Fin 27) : ℕ := (wp_2 s >>> 0) &&& 1048575
private def w_2_2 (s : Fin 27) : ℕ := (wp_2 s >>> 20) &&& 1048575
private def w_2_3 (s : Fin 27) : ℕ := (wp_2 s >>> 40) &&& 1048575
private def w_2_4 (s : Fin 27) : ℕ := (wp_2 s >>> 60) &&& 1048575
private def w_2_5 (s : Fin 27) : ℕ := (wp_2 s >>> 80) &&& 1048575
private def w_2_6 (s : Fin 27) : ℕ := (wp_2 s >>> 100) &&& 1048575
private lemma init_2_ok : ∀ v : Fin 3, initO1 2 v.val = (init_2 v).map st_2 := by decide
private lemma step_2_ok : ∀ s : Fin 27, ∀ v : Fin 3, stepO1 2 (st_2 s) v.val = (nxt_2 s v).map st_2 := by decide
private lemma w_2_1_ok : ∀ s : Fin 27, w_2_1 s = ∑ v : Fin 3, if (nxt_2 s v).isSome then 1 else 0 := by decide
private lemma w_2_2_ok : ∀ s : Fin 27, w_2_2 s = ∑ v : Fin 3, Option.elim (nxt_2 s v) 0 w_2_1 := by decide
private lemma w_2_3_ok : ∀ s : Fin 27, w_2_3 s = ∑ v : Fin 3, Option.elim (nxt_2 s v) 0 w_2_2 := by decide
private lemma w_2_4_ok : ∀ s : Fin 27, w_2_4 s = ∑ v : Fin 3, Option.elim (nxt_2 s v) 0 w_2_3 := by decide
private lemma w_2_5_ok : ∀ s : Fin 27, w_2_5 s = ∑ v : Fin 3, Option.elim (nxt_2 s v) 0 w_2_4 := by decide
private lemma w_2_6_ok : ∀ s : Fin 27, w_2_6 s = ∑ v : Fin 3, Option.elim (nxt_2 s v) 0 w_2_5 := by decide
private lemma a_2_val : a 2 = 193 := by
  have htot : (∑ v : Fin 3, Option.elim (init_2 v) 0 w_2_6) = 193 := by decide
  rw [← htot]
  exact a_eq_dfa_sum 2 27 st_2 init_2 nxt_2 w_2_1 w_2_2 w_2_3 w_2_4 w_2_5 w_2_6 init_2_ok step_2_ok w_2_1_ok w_2_2_ok w_2_3_ok w_2_4_ok w_2_5_ok w_2_6_ok
private def st_3 (s : Fin 62) : DState := unpackState (if s.val < 31 then (if s.val < 15 then (if s.val < 7 then (if s.val < 3 then (if s.val < 1 then 458752 else (if s.val < 2 then 103096385649 else 68770070770)) else (if s.val < 5 then (if s.val < 4 then 451 else 16777281) else (if s.val < 6 then 16777282 else 67))) else (if s.val < 11 then (if s.val < 9 then (if s.val < 8 then 50594018 else 195) else (if s.val < 10 then 393216 else 103079608401)) else (if s.val < 13 then (if s.val < 12 then 262144 else 68719738881) else (if s.val < 14 then 68719738882 else 393249)))) else (if s.val < 23 then (if s.val < 19 then (if s.val < 17 then (if s.val < 16 then 262178 else 393217) else (if s.val < 18 then 262145 else 262146)) else (if s.val < 21 then (if s.val < 20 then 103079608321 else 68719738930) else (if s.val < 22 then 259 else 65))) else (if s.val < 27 then (if s.val < 25 then (if s.val < 24 then 65536 else 16777329) else (if s.val < 26 then 50331842 else 66)) else (if s.val < 29 then (if s.val < 28 then 81 else 194) else (if s.val < 30 then 210 else 103079608337))))) else (if s.val < 46 then (if s.val < 38 then (if s.val < 34 then (if s.val < 32 then 33816738 else (if s.val < 33 then 131 else 68719738898)) else (if s.val < 36 then (if s.val < 35 then 17 else 33554562) else (if s.val < 37 then 130 else 18))) else (if s.val < 42 then (if s.val < 40 then (if s.val < 39 then 68770070738 else 33) else (if s.val < 41 then 103096385633 else 131072)) else (if s.val < 44 then (if s.val < 43 then 131073 else 34) else (if s.val < 45 then 16777313 else 34359869441)))) else (if s.val < 54 then (if s.val < 50 then (if s.val < 48 then (if s.val < 47 then 34359869521 else 50331874) else (if s.val < 49 then 16777297 else 50331858)) else (if s.val < 52 then (if s.val < 51 then 50594034 else 103079608433) else (if s.val < 53 then 103079608353 else 68719738914))) else (if s.val < 58 then (if s.val < 56 then (if s.val < 55 then 17170529 else 68719739090) else (if s.val < 57 then 103079608369 else 50331890)) else (if s.val < 60 then (if s.val < 59 then 103096385617 else 68770070754) else (if s.val < 61 then 17170545 else 68719739122))))))
private def init_3 (v : Fin 4) : Option (Fin 62) := (if v.val < 2 then (if v.val < 1 then some ⟨0, by decide⟩ else some ⟨1, by decide⟩) else (if v.val < 3 then some ⟨2, by decide⟩ else some ⟨3, by decide⟩))
private def nxt_3 (s : Fin 62) (v : Fin 4) : Option (Fin 62) := unpackNxt 62 (if s.val < 31 then (if s.val < 15 then (if s.val < 7 then (if s.val < 3 then (if s.val < 1 then 7522489344 else (if s.val < 2 then 9672067073 else 4298124298)) else (if s.val < 5 then (if s.val < 4 then 14693388 else 16792577) else (if s.val < 6 then 16794634 else 19941388))) else (if s.val < 11 then (if s.val < 9 then (if s.val < 8 then 23644360714 else 19936268) else (if s.val < 10 then 7522507776 else 9690965016)) else (if s.val < 13 then (if s.val < 12 then 7544527872 else 9694113792) else (if s.val < 14 then 4326453248 else 35467066368)))) else (if s.val < 23 then (if s.val < 19 then (if s.val < 17 then (if s.val < 16 then 23657971712 else 35471264768) else (if s.val < 18 then 35472313344 else 23662166016)) else (if s.val < 21 then (if s.val < 20 then 9690968064 else 4335890432) else (if s.val < 22 then 14680064 else 40984))) else (if s.val < 27 then (if s.val < 25 then (if s.val < 24 then 5120 else 16819201) else (if s.val < 26 then 16797706 else 46181418)) else (if s.val < 29 then (if s.val < 28 then 46104 else 46184490) else (if s.val < 30 then 50379818 else 9690989568))))) else (if s.val < 46 then (if s.val < 38 then (if s.val < 34 then (if s.val < 32 then 23644360704 else (if s.val < 33 then 19936256 else 4347424768)) else (if s.val < 36 then (if s.val < 35 then 5120 else 16797696) else (if s.val < 37 then 46184448 else 27291648))) else (if s.val < 42 then (if s.val < 40 then (if s.val < 39 then 4348455946 else 16797696) else (if s.val < 41 then 9672118273 else 6315008)) else (if s.val < 44 then (if s.val < 43 then 37784576 else 14680064) else (if s.val < 45 then 16831489 else 27291648)))) else (if s.val < 54 then (if s.val < 50 then (if s.val < 48 then (if s.val < 47 then 27288600 else 56643594) else (if s.val < 49 then 16833537 else 8399882)) else (if s.val < 52 then (if s.val < 51 then 23625477130 else 9672067096) else (if s.val < 53 then 9672076288 else 4353716224))) else (if s.val < 58 then (if s.val < 56 then (if s.val < 55 then 35467092993 else 4355832874) else (if s.val < 57 then 9672125440 else 62925834)) else (if s.val < 60 then (if s.val < 59 then 9672127489 else 4359990282) else (if s.val < 61 then 35467036673 else 4298161194)))))) v.val
private def wp_3 (s : Fin 62) : ℕ := (if s.val < 31 then (if s.val < 15 then (if s.val < 7 then (if s.val < 3 then (if s.val < 1 then 415789558870981329838865120231427 else (if s.val < 2 then 886088109267816790610589591273476 else 886088109267816790610589591273476)) else (if s.val < 5 then (if s.val < 4 then 415789558870981329838865120231427 else 457622038349921762845000401420291) else (if s.val < 6 then 328321631187446230552470100115459 else 253530219177603440969186401058819))) else (if s.val < 11 then (if s.val < 9 then (if s.val < 8 then 594528356367327353845107541409796 else 301700961329096189592454094127107) else (if s.val < 10 then 301700961329096189592454094127107 else 594528356367327353845107541409796)) else (if s.val < 13 then (if s.val < 12 then 253530219177603440969186401058819 else 328321631187446230552470100115459) else (if s.val < 14 then 457622038349921762845000401420291 else 463960292559988729467113092153347)))) else (if s.val < 23 then (if s.val < 19 then (if s.val < 17 then (if s.val < 16 then 275080281799331521253877322088450 else 254797863733197960608220265316355) else (if s.val < 18 then 216768332428162451114180796743683 else 174935845695661335806150360170498)) else (if s.val < 21 then (if s.val < 20 then 386633581767543426153103549792259 else 612275472024077483152736921845763) else (if s.val < 22 then 180006452932278684792158478663681 else 174935845695661335806150360170498))) else (if s.val < 27 then (if s.val < 25 then (if s.val < 24 then 180006452932278684792158478663681 else 612275472024077483152736921845763) else (if s.val < 26 then 386633581767543426153103549792259 else 216768332428162451114180796743683)) else (if s.val < 29 then (if s.val < 28 then 275080281799331521253877322088450 else 254797863733197960608220265316355) else (if s.val < 30 then 463960292559988729467113092153347 else 499454527500274517383388697985027))))) else (if s.val < 46 then (if s.val < 38 then (if s.val < 34 then (if s.val < 32 then 470298547978980362781250838069251 else (if s.val < 33 then 197753569797959245404833510850562 else 515933988930018958445633851097091)) else (if s.val < 36 then (if s.val < 35 then 180006452932278684792158478663681 else 262403773379196435089246846451714) else (if s.val < 37 then 174935845695661335806150360170498 else 262403773379196435089246846451714))) else (if s.val < 42 then (if s.val < 40 then (if s.val < 39 then 844255620117465188995904925859844 else 262403773379196435089246846451714) else (if s.val < 41 then 844255620117465188995904925859844 else 197753569797959245404833510850562)) else (if s.val < 44 then (if s.val < 43 then 174935845695661335806150360170498 else 180006452932278684792158478663681) else (if s.val < 45 then 515933988930018958445633851097091 else 262403773379196435089246846451714)))) else (if s.val < 54 then (if s.val < 50 then (if s.val < 48 then (if s.val < 47 then 470298547978980362781250838069251 else 499454527500274517383388697985027) else (if s.val < 49 then 555231172044208516953600175374339 else 595796010594334195011996376629251)) else (if s.val < 52 then (if s.val < 51 then 787211322555444403260413194534916 else 787211322555444403260413194534916) else (if s.val < 53 then 595796010594334195011996376629251 else 555231172044208516953600175374339))) else (if s.val < 58 then (if s.val < 56 then (if s.val < 55 then 713687553892273772467147519295492 else 713687553892273772467147519295492) else (if s.val < 57 then 695940446698003227539318242279427 else 695940446698003227539318242279427)) else (if s.val < 60 then (if s.val < 59 then 841720318917008730192911519449092 else 841720318917008730192911519449092) else (if s.val < 61 then 789746621338049222834148251533316 else 789746621338049222834148251533316))))))
private def w_3_1 (s : Fin 62) : ℕ := (wp_3 s >>> 0) &&& 1048575
private def w_3_2 (s : Fin 62) : ℕ := (wp_3 s >>> 20) &&& 1048575
private def w_3_3 (s : Fin 62) : ℕ := (wp_3 s >>> 40) &&& 1048575
private def w_3_4 (s : Fin 62) : ℕ := (wp_3 s >>> 60) &&& 1048575
private def w_3_5 (s : Fin 62) : ℕ := (wp_3 s >>> 80) &&& 1048575
private def w_3_6 (s : Fin 62) : ℕ := (wp_3 s >>> 100) &&& 1048575
private lemma init_3_ok : ∀ v : Fin 4, initO1 3 v.val = (init_3 v).map st_3 := by decide
private lemma step_3_ok_b : ∀ a : Fin 4, ∀ b : Fin 16, (if h : 16 * a.val + b.val < 62 then let s : Fin 62 := ⟨16 * a.val + b.val, h⟩; decide (∀ v : Fin 4, stepO1 3 (st_3 s) v.val = (nxt_3 s v).map st_3) else true) = true := by decide
private lemma step_3_ok : ∀ s : Fin 62, ∀ v : Fin 4, stepO1 3 (st_3 s) v.val = (nxt_3 s v).map st_3 := by
  intro s
  have h := step_3_ok_b ⟨s.val / 16, by omega⟩ ⟨s.val % 16, by omega⟩
  have hlt : 16 * (s.val / 16) + s.val % 16 < 62 := by omega
  rw [dif_pos hlt] at h
  have hse : (⟨16 * (s.val / 16) + s.val % 16, hlt⟩ : Fin 62) = s := by ext; dsimp; omega
  rw [hse] at h
  exact of_decide_eq_true h
private lemma w_3_1_ok_b : ∀ a : Fin 4, ∀ b : Fin 16, (if h : 16 * a.val + b.val < 62 then let s : Fin 62 := ⟨16 * a.val + b.val, h⟩; decide (w_3_1 s = ∑ v : Fin 4, if (nxt_3 s v).isSome then 1 else 0) else true) = true := by decide
private lemma w_3_1_ok : ∀ s : Fin 62, w_3_1 s = ∑ v : Fin 4, if (nxt_3 s v).isSome then 1 else 0 := by
  intro s
  have h := w_3_1_ok_b ⟨s.val / 16, by omega⟩ ⟨s.val % 16, by omega⟩
  have hlt : 16 * (s.val / 16) + s.val % 16 < 62 := by omega
  rw [dif_pos hlt] at h
  have hse : (⟨16 * (s.val / 16) + s.val % 16, hlt⟩ : Fin 62) = s := by ext; dsimp; omega
  rw [hse] at h
  exact of_decide_eq_true h
private lemma w_3_2_ok_b : ∀ a : Fin 4, ∀ b : Fin 16, (if h : 16 * a.val + b.val < 62 then let s : Fin 62 := ⟨16 * a.val + b.val, h⟩; decide (w_3_2 s = ∑ v : Fin 4, Option.elim (nxt_3 s v) 0 w_3_1) else true) = true := by decide
private lemma w_3_2_ok : ∀ s : Fin 62, w_3_2 s = ∑ v : Fin 4, Option.elim (nxt_3 s v) 0 w_3_1 := by
  intro s
  have h := w_3_2_ok_b ⟨s.val / 16, by omega⟩ ⟨s.val % 16, by omega⟩
  have hlt : 16 * (s.val / 16) + s.val % 16 < 62 := by omega
  rw [dif_pos hlt] at h
  have hse : (⟨16 * (s.val / 16) + s.val % 16, hlt⟩ : Fin 62) = s := by ext; dsimp; omega
  rw [hse] at h
  exact of_decide_eq_true h
private lemma w_3_3_ok_b : ∀ a : Fin 4, ∀ b : Fin 16, (if h : 16 * a.val + b.val < 62 then let s : Fin 62 := ⟨16 * a.val + b.val, h⟩; decide (w_3_3 s = ∑ v : Fin 4, Option.elim (nxt_3 s v) 0 w_3_2) else true) = true := by decide
private lemma w_3_3_ok : ∀ s : Fin 62, w_3_3 s = ∑ v : Fin 4, Option.elim (nxt_3 s v) 0 w_3_2 := by
  intro s
  have h := w_3_3_ok_b ⟨s.val / 16, by omega⟩ ⟨s.val % 16, by omega⟩
  have hlt : 16 * (s.val / 16) + s.val % 16 < 62 := by omega
  rw [dif_pos hlt] at h
  have hse : (⟨16 * (s.val / 16) + s.val % 16, hlt⟩ : Fin 62) = s := by ext; dsimp; omega
  rw [hse] at h
  exact of_decide_eq_true h
private lemma w_3_4_ok_b : ∀ a : Fin 4, ∀ b : Fin 16, (if h : 16 * a.val + b.val < 62 then let s : Fin 62 := ⟨16 * a.val + b.val, h⟩; decide (w_3_4 s = ∑ v : Fin 4, Option.elim (nxt_3 s v) 0 w_3_3) else true) = true := by decide
private lemma w_3_4_ok : ∀ s : Fin 62, w_3_4 s = ∑ v : Fin 4, Option.elim (nxt_3 s v) 0 w_3_3 := by
  intro s
  have h := w_3_4_ok_b ⟨s.val / 16, by omega⟩ ⟨s.val % 16, by omega⟩
  have hlt : 16 * (s.val / 16) + s.val % 16 < 62 := by omega
  rw [dif_pos hlt] at h
  have hse : (⟨16 * (s.val / 16) + s.val % 16, hlt⟩ : Fin 62) = s := by ext; dsimp; omega
  rw [hse] at h
  exact of_decide_eq_true h
private lemma w_3_5_ok_b : ∀ a : Fin 4, ∀ b : Fin 16, (if h : 16 * a.val + b.val < 62 then let s : Fin 62 := ⟨16 * a.val + b.val, h⟩; decide (w_3_5 s = ∑ v : Fin 4, Option.elim (nxt_3 s v) 0 w_3_4) else true) = true := by decide
private lemma w_3_5_ok : ∀ s : Fin 62, w_3_5 s = ∑ v : Fin 4, Option.elim (nxt_3 s v) 0 w_3_4 := by
  intro s
  have h := w_3_5_ok_b ⟨s.val / 16, by omega⟩ ⟨s.val % 16, by omega⟩
  have hlt : 16 * (s.val / 16) + s.val % 16 < 62 := by omega
  rw [dif_pos hlt] at h
  have hse : (⟨16 * (s.val / 16) + s.val % 16, hlt⟩ : Fin 62) = s := by ext; dsimp; omega
  rw [hse] at h
  exact of_decide_eq_true h
private lemma w_3_6_ok_b : ∀ a : Fin 4, ∀ b : Fin 16, (if h : 16 * a.val + b.val < 62 then let s : Fin 62 := ⟨16 * a.val + b.val, h⟩; decide (w_3_6 s = ∑ v : Fin 4, Option.elim (nxt_3 s v) 0 w_3_5) else true) = true := by decide
private lemma w_3_6_ok : ∀ s : Fin 62, w_3_6 s = ∑ v : Fin 4, Option.elim (nxt_3 s v) 0 w_3_5 := by
  intro s
  have h := w_3_6_ok_b ⟨s.val / 16, by omega⟩ ⟨s.val % 16, by omega⟩
  have hlt : 16 * (s.val / 16) + s.val % 16 < 62 := by omega
  rw [dif_pos hlt] at h
  have hse : (⟨16 * (s.val / 16) + s.val % 16, hlt⟩ : Fin 62) = s := by ext; dsimp; omega
  rw [hse] at h
  exact of_decide_eq_true h
private lemma a_3_val : a 3 = 2054 := by
  have htot : (∑ v : Fin 4, Option.elim (init_3 v) 0 w_3_6) = 2054 := by decide
  rw [← htot]
  exact a_eq_dfa_sum 3 62 st_3 init_3 nxt_3 w_3_1 w_3_2 w_3_3 w_3_4 w_3_5 w_3_6 init_3_ok step_3_ok w_3_1_ok w_3_2_ok w_3_3_ok w_3_4_ok w_3_5_ok w_3_6_ok
private def st_4 (s : Fin 109) : DState := unpackState (if s.val < 54 then (if s.val < 27 then (if s.val < 13 then (if s.val < 6 then (if s.val < 3 then (if s.val < 1 then 983040 else (if s.val < 2 then 240535863409 else 206209548530)) else (if s.val < 4 then 137556918771 else (if s.val < 5 then 964 else 16777281))) else (if s.val < 9 then (if s.val < 7 then 16777282 else (if s.val < 8 then 16777283 else 68)) else (if s.val < 11 then (if s.val < 10 then 51118306 else 50856163) else (if s.val < 12 then 196 else 917504)))) else (if s.val < 20 then (if s.val < 16 then (if s.val < 14 then 240519086161 else (if s.val < 15 then 117965283 else 452)) else (if s.val < 18 then (if s.val < 17 then 786432 else 206159216721) else (if s.val < 19 then 206159216850 else 524288))) else (if s.val < 23 then (if s.val < 21 then 137439477761 else (if s.val < 22 then 137439477762 else 137439477763)) else (if s.val < 25 then (if s.val < 24 then 917537 else 786466) else (if s.val < 26 then 524323 else 917505))))) else (if s.val < 40 then (if s.val < 33 then (if s.val < 30 then (if s.val < 28 then 786433 else (if s.val < 29 then 786434 else 524289)) else (if s.val < 31 then 524290 else (if s.val < 32 then 524291 else 240519086081))) else (if s.val < 36 then (if s.val < 34 then 206159216690 else (if s.val < 35 then 67633443 else 260)) else (if s.val < 38 then (if s.val < 37 then 206159216641 else 137439477811) else (if s.val < 39 then 516 else 65)))) else (if s.val < 47 then (if s.val < 43 then (if s.val < 41 then 65536 else (if s.val < 42 then 16777329 else 50331842)) else (if s.val < 45 then (if s.val < 44 then 50331843 else 206159216642) else (if s.val < 46 then 66 else 194))) else (if s.val < 50 then (if s.val < 48 then 131072 else (if s.val < 49 then 34359869521 else 50331890)) else (if s.val < 52 then (if s.val < 51 then 117440963 else 67) else (if s.val < 53 then 81 else 195)))))) else (if s.val < 81 then (if s.val < 67 then (if s.val < 60 then (if s.val < 57 then (if s.val < 55 then 210 else (if s.val < 56 then 451 else 467)) else (if s.val < 58 then 240519086097 else (if s.val < 59 then 34341026 else 34078883))) else (if s.val < 63 then (if s.val < 61 then 132 else (if s.val < 62 then 206159216658 else 137439477779)) else (if s.val < 65 then (if s.val < 64 then 17 else 33554562) else (if s.val < 66 then 33554563 else 130)))) else (if s.val < 74 then (if s.val < 70 then (if s.val < 68 then 18 else (if s.val < 69 then 67109123 else 131)) else (if s.val < 72 then (if s.val < 71 then 259 else 19) else (if s.val < 73 then 206209548498 else 137556918739))) else (if s.val < 77 then (if s.val < 75 then 33 else (if s.val < 76 then 240535863393 else 131073)) else (if s.val < 79 then (if s.val < 78 then 34 else 34359869441) else (if s.val < 80 then 206209548514 else 262144))))) else (if s.val < 95 then (if s.val < 88 then (if s.val < 84 then (if s.val < 82 then 262145 else (if s.val < 83 then 262146 else 35)) else (if s.val < 86 then (if s.val < 85 then 16777313 else 68719738881) else (if s.val < 87 then 50331874 else 68719738882))) else (if s.val < 91 then (if s.val < 89 then 68719738961 else (if s.val < 90 then 68719739090 else 117440995)) else (if s.val < 93 then (if s.val < 92 then 16777297 else 50331858) else (if s.val < 94 then 117440979 else 51118322)))) else (if s.val < 102 then (if s.val < 98 then (if s.val < 96 then 117965299 else (if s.val < 97 then 240519086193 else 206159216882)) else (if s.val < 100 then (if s.val < 99 then 240519086113 else 206159216674) else (if s.val < 101 then 137439477795 else 17694817))) else (if s.val < 105 then (if s.val < 103 then 137439478227 else (if s.val < 104 then 240519086129 else 117441011)) else (if s.val < 107 then (if s.val < 106 then 240535863377 else 137556918755) else (if s.val < 108 then 17694833 else 137439478259)))))))
private def init_4 (v : Fin 5) : Option (Fin 109) := (if v.val < 2 then (if v.val < 1 then some ⟨0, by decide⟩ else some ⟨1, by decide⟩) else (if v.val < 3 then some ⟨2, by decide⟩ else (if v.val < 4 then some ⟨3, by decide⟩ else some ⟨4, by decide⟩)))
private def nxt_4 (s : Fin 109) (v : Fin 5) : Option (Fin 109) := unpackNxt 109 (if s.val < 54 then (if s.val < 27 then (if s.val < 13 then (if s.val < 6 then (if s.val < 3 then (if s.val < 1 then 9904201930752 else (if s.val < 2 then 13205961181185 else 17608295331853)) else (if s.val < 4 then 5501873047569 else (if s.val < 5 then 24719152148 else 27943526401))) else (if s.val < 9 then (if s.val < 7 then 27943529485 else (if s.val < 8 then 27947724817 else 34392274964)) else (if s.val < 11 then (if s.val < 10 then 39620035249165 else 42921786119185) else (if s.val < 12 then 34392265748 else 9904201965568)))) else (if s.val < 20 then (if s.val < 16 then (if s.val < 14 then 13241429305385 else (if s.val < 15 then 42921802896401 else 34382828564)) else (if s.val < 18 then (if s.val < 17 then 9904242860032 else 13241433499689) else (if s.val < 19 then 17646999356464 else 9951487500288))) else (if s.val < 23 then (if s.val < 21 then 13252170929152 else (if s.val < 22 then 17652373312512 else 5558819148800)) else (if s.val < 25 then (if s.val < 24 then 67134695729152 else 39620064575488) else (if s.val < 26 then 42948599218176 else 67141144477696))))) else (if s.val < 40 then (if s.val < 33 then (if s.val < 30 then (if s.val < 28 then 67141146574848 else (if s.val < 29 then 39656578088960 else 67145441542144)) else (if s.val < 31 then 39658725572608 else (if s.val < 32 then 42958262894592 else 13241429316608))) else (if s.val < 36 then (if s.val < 34 then 17608368772096 else (if s.val < 35 then 42921802858496 else 34382807040)) else (if s.val < 38 then (if s.val < 37 then 13241433510912 else 5577072759808) else (if s.val < 39 then 24696061952 else 76841)))) else (if s.val < 47 then (if s.val < 43 then (if s.val < 41 then 6144 else (if s.val < 42 then 27943579649 else 27943535629)) else (if s.val < 45 then (if s.val < 44 then 27947734033 else 17647004603392) else (if s.val < 46 then 81867824 else 81869872))) else (if s.val < 50 then (if s.val < 48 then 7380992 else (if s.val < 49 then 45131817 else 28001187853)) else (if s.val < 52 then (if s.val < 51 then 27964511249 else 90281429073) else (if s.val < 53 then 87081 else 90281433169)))))) else (if s.val < 81 then (if s.val < 67 then (if s.val < 60 then (if s.val < 57 then (if s.val < 55 then 91276336 else (if s.val < 56 then 90286676049 else 97804969041)) else (if s.val < 58 then 13241429356544 else (if s.val < 59 then 39620035249152 else 42921786119168))) else (if s.val < 63 then (if s.val < 61 then 34392265728 else (if s.val < 62 then 17647044449280 else 5598547596288)) else (if s.val < 65 then (if s.val < 64 then 6144 else 27943535616) else (if s.val < 66 then 27947734016 else 81869824)))) else (if s.val < 74 then (if s.val < 70 then (if s.val < 68 then 45143040 else (if s.val < 69 then 27964473344 else 90281433088)) else (if s.val < 72 then (if s.val < 71 then 90286587904 else 54818558976) else (if s.val < 73 then 17608391800845 else 5600657295377))) else (if s.val < 77 then (if s.val < 75 then 27943535616 else (if s.val < 76 then 13205961278465 else 68222976)) else (if s.val < 79 then (if s.val < 78 then 27964473344 else 45143040) else (if s.val < 80 then 17608394946573 else 8638210048))))) else (if s.val < 95 then (if s.val < 88 then (if s.val < 84 then (if s.val < 82 then 70937280512 else (if s.val < 83 then 74159489024 else 24696061952)) else (if s.val < 86 then (if s.val < 85 then 27943603201 else 47293977600) else (if s.val < 87 then 28022178829 else 54818558976))) else (if s.val < 91 then (if s.val < 89 then 47293966377 else (if s.val < 90 then 54813312048 else 108495148049)) else (if s.val < 93 then (if s.val < 92 then 27943606273 else 27927787533) else (if s.val < 94 then 16126068753 else 39620002723853)))) else (if s.val < 102 then (if s.val < 98 then (if s.val < 96 then 42885268391953 else (if s.val < 97 then 13205961181225 else 17608295367728)) else (if s.val < 100 then (if s.val < 99 then 13205961193472 else 17608312148992) else (if s.val < 101 then 5608211272704 else 67134695776257))) else (if s.val < 105 then (if s.val < 103 then 5610395493457 else (if s.val < 104 then 13205961287680 else 114910316561)) else (if s.val < 107 then (if s.val < 106 then 13205961289729 else 5614615939089) else (if s.val < 108 then 67134695671809 else 5501947569233))))))) v.val
private def wp_4 (s : Fin 109) : ℕ := (if s.val < 54 then (if s.val < 27 then (if s.val < 13 then (if s.val < 6 then (if s.val < 3 then (if s.val < 1 then 1707525901315288643224415095488516 else (if s.val < 2 then 3396037015821843853367953398431749 else 3401107623058463508196970730618885)) else (if s.val < 4 then 3396037015821843853367953398431749 else (if s.val < 5 then 1707525901315288643224415095488516 else 1862179293885945744033383097303044))) else (if s.val < 9 then (if s.val < 7 then 1436248568898794782628489427156996 else (if s.val < 8 then 1090179855904544430420193610563588 else 907638117487854165194954435985412)) else (if s.val < 11 then (if s.val < 10 then 2390789763430785184910197874753541 else 1877391119222582167369820179267589) else (if s.val < 12 then 1020459059593804338815738726842372 else 1289201073884873348467138318303236)))) else (if s.val < 20 then (if s.val < 16 then (if s.val < 14 then 2179092058790994004220176665411589 else (if s.val < 15 then 2179092058790994004220176665411589 else 1289201073884873348467138318303236)) else (if s.val < 18 then (if s.val < 17 then 1020459059593804338815738726842372 else 1877391119222582167369820179267589) else (if s.val < 19 then 2390789763430785184910197874753541 else 907638117487854165194954435985412))) else (if s.val < 23 then (if s.val < 21 then 1090179855904544430420193610563588 else (if s.val < 22 then 1436248568898794782628489427156996 else 1862179293885945744033383097303044)) else (if s.val < 25 then (if s.val < 24 then 1981338490201962884277379592617988 else 1273989235250041380144838639353859) else (if s.val < 26 then 832846693388737038548921322831874 else 1074968034194685465930942587600900))))) else (if s.val < 40 then (if s.val < 33 then (if s.val < 30 then (if s.val < 28 then 855664415073189073532466230198276 else (if s.val < 29 then 698475685034279019956549369987075 else 766928845251911093837395204767748)) else (if s.val < 31 then 622416627259914738193699975462915 else (if s.val < 32 then 556498776705225625027973828575234 else 1521181200217577854490812834906116))) else (if s.val < 36 then (if s.val < 34 then 2452904670647266888406025776398340 else (if s.val < 35 then 1434980912253923620088094982668291 else 631290193550773998916081977131010)) else (if s.val < 38 then (if s.val < 37 then 1219480260649166017640456348762116 else 2290645332162815972074679860985860) else (if s.val < 39 then 589457708027199856143085810483201 else 556498776705225625027973828575234)))) else (if s.val < 47 then (if s.val < 43 then (if s.val < 41 then 589457708027199856143085810483201 else (if s.val < 42 then 2290645332162815972074679860985860 else 1598507898920759197047709060038660)) else (if s.val < 45 then (if s.val < 44 then 1219480260649166017640456348762116 else 1598507898920759197047709060038660) else (if s.val < 46 then 622416627259914738193699975462915 else 698475685034279019956549369987075))) else (if s.val < 50 then (if s.val < 48 then 631290193550773998916081977131010 else (if s.val < 49 then 1434980912253923620088094982668291 else 2452904670647266888406025776398340)) else (if s.val < 52 then (if s.val < 51 then 1521181200217577854490812834906116 else 766928845251911093837395204767748) else (if s.val < 53 then 832846693388737038548921322831874 else 855664415073189073532466230198276)))))) else (if s.val < 81 then (if s.val < 67 then (if s.val < 60 then (if s.val < 57 then (if s.val < 55 then 1273989235250041380144838639353859 else (if s.val < 56 then 1074968034194685465930942587600900 else 1981338490201962884277379592617988)) else (if s.val < 58 then 1935703073429456821814341153062916 else (if s.val < 59 then 1957253117917286078661249851195396 else 1535125343521891680002108389588996))) else (if s.val < 63 then (if s.val < 61 then 718758115189680000128231614185475 else (if s.val < 62 then 1898941186680016984881939668271108 else 2024438623907910158452602730184708)) else (if s.val < 65 then (if s.val < 64 then 589457708027199856143085810483201 else 1164971253407260090798761036480515) else (if s.val < 66 then 877214484948475530272744559083523 else 494383876742297686297316855644162)))) else (if s.val < 74 then (if s.val < 70 then (if s.val < 68 then 777070053680507470358731152162818 else (if s.val < 69 then 777070053680507470358731152162818 else 619881328477311071542569036939267)) else (if s.val < 72 then (if s.val < 71 then 556498776705225625027973828575234 else 1164971253407260090798761036480515) else (if s.val < 73 then 3226171777362806784081236847493125 else 3265468956850215424981901337690117))) else (if s.val < 77 then (if s.val < 75 then 1164971253407260090798761036480515 else (if s.val < 76 then 3265468956850215424981901337690117 else 556498776705225625027973828575234)) else (if s.val < 79 then (if s.val < 78 then 777070053680507470358731152162818 else 777070053680507470358731152162818) else (if s.val < 80 then 3226171777362806784081236847493125 else 718758115189680000128231614185475))))) else (if s.val < 95 then (if s.val < 88 then (if s.val < 84 then (if s.val < 82 then 619881328477311071542569036939267 else (if s.val < 83 then 494383876742297686297316855644162 else 589457708027199856143085810483201)) else (if s.val < 86 then (if s.val < 85 then 2024438623907910158452602730184708 else 877214484948475530272744559083523) else (if s.val < 87 then 1898941186680016984881939668271108 else 1164971253407260090798761036480515))) else (if s.val < 91 then (if s.val < 89 then 1535125343521891680002108389588996 else (if s.val < 90 then 1957253117917286078661249851195396 else 1935703073429456821814341153062916)) else (if s.val < 93 then (if s.val < 92 then 2129653652741079787056956931309572 else 2171486146727138125896871141441540) else (if s.val < 94 then 2427551656224855272837249839923204 else 2915597276339228588669075547226117)))) else (if s.val < 102 then (if s.val < 98 then (if s.val < 96 then 3014474060633742419258766929166341 else (if s.val < 97 then 3014474060633742419258766929166341 else 2915597276339228588669075547226117)) else (if s.val < 100 then (if s.val < 99 then 2427551656224855272837249839923204 else 2171486146727138125896871141441540) else (if s.val < 101 then 2129653652741079787056956931309572 else 2820523442636477085438156968296453))) else (if s.val < 105 then (if s.val < 103 then 2820523442636477085438156968296453 else (if s.val < 104 then 2776155678882045126995052011192324 else 2776155678882045126995052011192324)) else (if s.val < 107 then (if s.val < 106 then 3255327750839463770155298537340933 else 3255327750839463770155298537340933) else (if s.val < 108 then 3023347605163932315230705847107589 else 3023347605163932315230705847107589)))))))
private def w_4_1 (s : Fin 109) : ℕ := (wp_4 s >>> 0) &&& 1048575
private def w_4_2 (s : Fin 109) : ℕ := (wp_4 s >>> 20) &&& 1048575
private def w_4_3 (s : Fin 109) : ℕ := (wp_4 s >>> 40) &&& 1048575
private def w_4_4 (s : Fin 109) : ℕ := (wp_4 s >>> 60) &&& 1048575
private def w_4_5 (s : Fin 109) : ℕ := (wp_4 s >>> 80) &&& 1048575
private def w_4_6 (s : Fin 109) : ℕ := (wp_4 s >>> 100) &&& 1048575
private lemma init_4_ok : ∀ v : Fin 5, initO1 4 v.val = (init_4 v).map st_4 := by decide
private lemma step_4_ok_b : ∀ a : Fin 7, ∀ b : Fin 16, (if h : 16 * a.val + b.val < 109 then let s : Fin 109 := ⟨16 * a.val + b.val, h⟩; decide (∀ v : Fin 5, stepO1 4 (st_4 s) v.val = (nxt_4 s v).map st_4) else true) = true := by decide
private lemma step_4_ok : ∀ s : Fin 109, ∀ v : Fin 5, stepO1 4 (st_4 s) v.val = (nxt_4 s v).map st_4 := by
  intro s
  have h := step_4_ok_b ⟨s.val / 16, by omega⟩ ⟨s.val % 16, by omega⟩
  have hlt : 16 * (s.val / 16) + s.val % 16 < 109 := by omega
  rw [dif_pos hlt] at h
  have hse : (⟨16 * (s.val / 16) + s.val % 16, hlt⟩ : Fin 109) = s := by ext; dsimp; omega
  rw [hse] at h
  exact of_decide_eq_true h
private lemma w_4_1_ok_b : ∀ a : Fin 7, ∀ b : Fin 16, (if h : 16 * a.val + b.val < 109 then let s : Fin 109 := ⟨16 * a.val + b.val, h⟩; decide (w_4_1 s = ∑ v : Fin 5, if (nxt_4 s v).isSome then 1 else 0) else true) = true := by decide
private lemma w_4_1_ok : ∀ s : Fin 109, w_4_1 s = ∑ v : Fin 5, if (nxt_4 s v).isSome then 1 else 0 := by
  intro s
  have h := w_4_1_ok_b ⟨s.val / 16, by omega⟩ ⟨s.val % 16, by omega⟩
  have hlt : 16 * (s.val / 16) + s.val % 16 < 109 := by omega
  rw [dif_pos hlt] at h
  have hse : (⟨16 * (s.val / 16) + s.val % 16, hlt⟩ : Fin 109) = s := by ext; dsimp; omega
  rw [hse] at h
  exact of_decide_eq_true h
private lemma w_4_2_ok_b : ∀ a : Fin 7, ∀ b : Fin 16, (if h : 16 * a.val + b.val < 109 then let s : Fin 109 := ⟨16 * a.val + b.val, h⟩; decide (w_4_2 s = ∑ v : Fin 5, Option.elim (nxt_4 s v) 0 w_4_1) else true) = true := by decide
private lemma w_4_2_ok : ∀ s : Fin 109, w_4_2 s = ∑ v : Fin 5, Option.elim (nxt_4 s v) 0 w_4_1 := by
  intro s
  have h := w_4_2_ok_b ⟨s.val / 16, by omega⟩ ⟨s.val % 16, by omega⟩
  have hlt : 16 * (s.val / 16) + s.val % 16 < 109 := by omega
  rw [dif_pos hlt] at h
  have hse : (⟨16 * (s.val / 16) + s.val % 16, hlt⟩ : Fin 109) = s := by ext; dsimp; omega
  rw [hse] at h
  exact of_decide_eq_true h
private lemma w_4_3_ok_b : ∀ a : Fin 7, ∀ b : Fin 16, (if h : 16 * a.val + b.val < 109 then let s : Fin 109 := ⟨16 * a.val + b.val, h⟩; decide (w_4_3 s = ∑ v : Fin 5, Option.elim (nxt_4 s v) 0 w_4_2) else true) = true := by decide
private lemma w_4_3_ok : ∀ s : Fin 109, w_4_3 s = ∑ v : Fin 5, Option.elim (nxt_4 s v) 0 w_4_2 := by
  intro s
  have h := w_4_3_ok_b ⟨s.val / 16, by omega⟩ ⟨s.val % 16, by omega⟩
  have hlt : 16 * (s.val / 16) + s.val % 16 < 109 := by omega
  rw [dif_pos hlt] at h
  have hse : (⟨16 * (s.val / 16) + s.val % 16, hlt⟩ : Fin 109) = s := by ext; dsimp; omega
  rw [hse] at h
  exact of_decide_eq_true h
private lemma w_4_4_ok_b : ∀ a : Fin 7, ∀ b : Fin 16, (if h : 16 * a.val + b.val < 109 then let s : Fin 109 := ⟨16 * a.val + b.val, h⟩; decide (w_4_4 s = ∑ v : Fin 5, Option.elim (nxt_4 s v) 0 w_4_3) else true) = true := by decide
private lemma w_4_4_ok : ∀ s : Fin 109, w_4_4 s = ∑ v : Fin 5, Option.elim (nxt_4 s v) 0 w_4_3 := by
  intro s
  have h := w_4_4_ok_b ⟨s.val / 16, by omega⟩ ⟨s.val % 16, by omega⟩
  have hlt : 16 * (s.val / 16) + s.val % 16 < 109 := by omega
  rw [dif_pos hlt] at h
  have hse : (⟨16 * (s.val / 16) + s.val % 16, hlt⟩ : Fin 109) = s := by ext; dsimp; omega
  rw [hse] at h
  exact of_decide_eq_true h
private lemma w_4_5_ok_b : ∀ a : Fin 7, ∀ b : Fin 16, (if h : 16 * a.val + b.val < 109 then let s : Fin 109 := ⟨16 * a.val + b.val, h⟩; decide (w_4_5 s = ∑ v : Fin 5, Option.elim (nxt_4 s v) 0 w_4_4) else true) = true := by decide
private lemma w_4_5_ok : ∀ s : Fin 109, w_4_5 s = ∑ v : Fin 5, Option.elim (nxt_4 s v) 0 w_4_4 := by
  intro s
  have h := w_4_5_ok_b ⟨s.val / 16, by omega⟩ ⟨s.val % 16, by omega⟩
  have hlt : 16 * (s.val / 16) + s.val % 16 < 109 := by omega
  rw [dif_pos hlt] at h
  have hse : (⟨16 * (s.val / 16) + s.val % 16, hlt⟩ : Fin 109) = s := by ext; dsimp; omega
  rw [hse] at h
  exact of_decide_eq_true h
private lemma w_4_6_ok_b : ∀ a : Fin 7, ∀ b : Fin 16, (if h : 16 * a.val + b.val < 109 then let s : Fin 109 := ⟨16 * a.val + b.val, h⟩; decide (w_4_6 s = ∑ v : Fin 5, Option.elim (nxt_4 s v) 0 w_4_5) else true) = true := by decide
private lemma w_4_6_ok : ∀ s : Fin 109, w_4_6 s = ∑ v : Fin 5, Option.elim (nxt_4 s v) 0 w_4_5 := by
  intro s
  have h := w_4_6_ok_b ⟨s.val / 16, by omega⟩ ⟨s.val % 16, by omega⟩
  have hlt : 16 * (s.val / 16) + s.val % 16 < 109 := by omega
  rw [dif_pos hlt] at h
  have hse : (⟨16 * (s.val / 16) + s.val % 16, hlt⟩ : Fin 109) = s := by ext; dsimp; omega
  rw [hse] at h
  exact of_decide_eq_true h
private lemma a_4_val : a 4 = 10735 := by
  have htot : (∑ v : Fin 5, Option.elim (init_4 v) 0 w_4_6) = 10735 := by decide
  rw [← htot]
  exact a_eq_dfa_sum 4 109 st_4 init_4 nxt_4 w_4_1 w_4_2 w_4_3 w_4_4 w_4_5 w_4_6 init_4_ok step_4_ok w_4_1_ok w_4_2_ok w_4_3_ok w_4_4_ok w_4_5_ok w_4_6_ok
private def st_5 (s : Fin 168) : DState := unpackState (if s.val < 84 then (if s.val < 42 then (if s.val < 21 then (if s.val < 10 then (if s.val < 5 then (if s.val < 2 then (if s.val < 1 then 2031616 else 515414818929) else (if s.val < 3 then 481088504050 else (if s.val < 4 then 412435874291 else 275130614772))) else (if s.val < 7 then (if s.val < 6 then 1989 else 16777281) else (if s.val < 8 then 16777282 else (if s.val < 9 then 16777283 else 16777284)))) else (if s.val < 15 then (if s.val < 12 then (if s.val < 11 then 69 else 52166882) else (if s.val < 13 then 51904739 else (if s.val < 14 then 51380452 else 197))) else (if s.val < 18 then (if s.val < 16 then 1966080 else (if s.val < 17 then 515398041681 else 119013859)) else (if s.val < 19 then 118489572 else (if s.val < 20 then 453 else 1835008))))) else (if s.val < 31 then (if s.val < 26 then (if s.val < 23 then (if s.val < 22 then 481038172241 else 481038172370) else (if s.val < 24 then 252707812 else (if s.val < 25 then 965 else 1572864))) else (if s.val < 28 then (if s.val < 27 then 412318433361 else 412318433490) else (if s.val < 29 then 412318433747 else (if s.val < 30 then 1048576 else 274878955521)))) else (if s.val < 36 then (if s.val < 33 then (if s.val < 32 then 274878955522 else 274878955523) else (if s.val < 34 then 274878955524 else (if s.val < 35 then 1966113 else 1835042))) else (if s.val < 39 then (if s.val < 37 then 1572899 else (if s.val < 38 then 1048612 else 1966081)) else (if s.val < 40 then 1835009 else (if s.val < 41 then 1835010 else 1572865)))))) else (if s.val < 63 then (if s.val < 52 then (if s.val < 47 then (if s.val < 44 then (if s.val < 43 then 1572866 else 1572867) else (if s.val < 45 then 1048577 else (if s.val < 46 then 1048578 else 1048579))) else (if s.val < 49 then (if s.val < 48 then 1048580 else 515398041601) else (if s.val < 50 then 481038172210 else (if s.val < 51 then 68682019 else 68157732)))) else (if s.val < 57 then (if s.val < 54 then (if s.val < 53 then 261 else 481038172161) else (if s.val < 55 then 412318433331 else (if s.val < 56 then 135266852 else 517))) else (if s.val < 60 then (if s.val < 58 then 412318433281 else (if s.val < 59 then 274878955572 else 1029)) else (if s.val < 61 then 65 else (if s.val < 62 then 65536 else 16777329))))) else (if s.val < 73 then (if s.val < 68 then (if s.val < 65 then (if s.val < 64 then 50331842 else 50331843) else (if s.val < 66 then 50331844 else (if s.val < 67 then 481038172162 else 412318433282))) else (if s.val < 70 then (if s.val < 69 then 66 else 194) else (if s.val < 71 then 131072 else (if s.val < 72 then 34359869521 else 50331890)))) else (if s.val < 78 then (if s.val < 75 then (if s.val < 74 then 117440963 else 117440964) else (if s.val < 76 then 412318433283 else (if s.val < 77 then 67 else 195))) else (if s.val < 81 then (if s.val < 79 then 451 else (if s.val < 80 then 262144 else 68719738961)) else (if s.val < 82 then 68719739090 else (if s.val < 83 then 117441011 else 251659204))))))) else (if s.val < 126 then (if s.val < 105 then (if s.val < 94 then (if s.val < 89 then (if s.val < 86 then (if s.val < 85 then 68 else 81) else (if s.val < 87 then 196 else (if s.val < 88 then 210 else 452))) else (if s.val < 91 then (if s.val < 90 then 467 else 964) else (if s.val < 92 then 980 else (if s.val < 93 then 515398041617 else 35389602)))) else (if s.val < 99 then (if s.val < 96 then (if s.val < 95 then 35127459 else 34603172) else (if s.val < 97 then 133 else (if s.val < 98 then 481038172178 else 412318433299))) else (if s.val < 102 then (if s.val < 100 then 274878955540 else (if s.val < 101 then 17 else 33554562)) else (if s.val < 103 then 33554563 else (if s.val < 104 then 33554564 else 130))))) else (if s.val < 115 then (if s.val < 110 then (if s.val < 107 then (if s.val < 106 then 18 else 67109123) else (if s.val < 108 then 67109124 else (if s.val < 109 then 131 else 259))) else (if s.val < 112 then (if s.val < 111 then 19 else 134218244) else (if s.val < 113 then 132 else (if s.val < 114 then 260 else 516)))) else (if s.val < 120 then (if s.val < 117 then (if s.val < 116 then 20 else 481088504018) else (if s.val < 118 then 412435874259 else (if s.val < 119 then 275130614740 else 33))) else (if s.val < 123 then (if s.val < 121 then 515414818913 else (if s.val < 122 then 131073 else 34)) else (if s.val < 124 then 34359869441 else (if s.val < 125 then 481088504034 else 262145)))))) else (if s.val < 147 then (if s.val < 136 then (if s.val < 131 then (if s.val < 128 then (if s.val < 127 then 262146 else 35) else (if s.val < 129 then 68719738881 else (if s.val < 130 then 68719738882 else 412435874275))) else (if s.val < 133 then (if s.val < 132 then 524288 else 524289) else (if s.val < 134 then 524290 else (if s.val < 135 then 524291 else 36)))) else (if s.val < 141 then (if s.val < 138 then (if s.val < 137 then 16777313 else 137439477761) else (if s.val < 139 then 50331874 else (if s.val < 140 then 137439477762 else 117440995))) else (if s.val < 144 then (if s.val < 142 then 137439477763 else (if s.val < 143 then 137439477841 else 137439477970)) else (if s.val < 145 then 137439478227 else (if s.val < 146 then 251659236 else 16777297))))) else (if s.val < 157 then (if s.val < 152 then (if s.val < 149 then (if s.val < 148 then 50331858 else 117440979) else (if s.val < 150 then 251659220 else (if s.val < 151 then 52166898 else 119013875))) else (if s.val < 154 then (if s.val < 153 then 252707828 else 515398041713) else (if s.val < 155 then 481038172402 else (if s.val < 156 then 412318433779 else 515398041633)))) else (if s.val < 162 then (if s.val < 159 then (if s.val < 158 then 481038172194 else 412318433315) else (if s.val < 160 then 274878955556 else (if s.val < 161 then 18743393 else 274878956500))) else (if s.val < 165 then (if s.val < 163 then 515398041649 else (if s.val < 164 then 251659252 else 515414818897)) else (if s.val < 166 then 275130614756 else (if s.val < 167 then 18743409 else 274878956532))))))))
private def init_5 (v : Fin 6) : Option (Fin 168) := (if v.val < 3 then (if v.val < 1 then some ⟨0, by decide⟩ else (if v.val < 2 then some ⟨1, by decide⟩ else some ⟨2, by decide⟩)) else (if v.val < 4 then some ⟨3, by decide⟩ else (if v.val < 5 then some ⟨4, by decide⟩ else some ⟨5, by decide⟩)))
private def nxt_5 (s : Fin 168) (v : Fin 6) : Option (Fin 168) := unpackNxt 168 (if s.val < 84 then (if s.val < 42 then (if s.val < 21 then (if s.val < 10 then (if s.val < 5 then (if s.val < 2 then (if s.val < 1 then 12395903763618816 else 16903905736656897) else (if s.val < 3 then 22538908188296208 else (if s.val < 4 then 28173890269239317 else 6760928167095322))) else (if s.val < 7 then (if s.val < 6 then 37418862410782 else 41821208087553) else (if s.val < 8 then 41821208091664 else (if s.val < 9 then 41821213335573 else 41828731627546)))) else (if s.val < 15 then (if s.val < 12 then (if s.val < 11 then 52827072279582 else 59729924480615440) else (if s.val < 13 then 64237926440032277 else (if s.val < 14 then 67618912886384666 else 52827072265246))) else (if s.val < 18 then (if s.val < 16 then 12395903763674112 else (if s.val < 17 then 16961136230464574 else 64237926467295253)) else (if s.val < 19 then 67618912912599066 else (if s.val < 20 then 52827057585182 else 12395903827637248))))) else (if s.val < 31 then (if s.val < 26 then (if s.val < 23 then (if s.val < 22 then 16961136236756030 else 22600541042450503) else (if s.val < 24 then 67618947272337434 else (if s.val < 25 then 52812025199646 else 12395976842081280))) else (if s.val < 28 then (if s.val < 27 then 16961150195399742 else 22600546411159623) else (if s.val < 29 then 28239945854436432 else (if s.val < 30 then 12478440214164480 else 16984239939606528)))) else (if s.val < 36 then (if s.val < 33 then (if s.val < 32 then 22615939589691392 else 28247649958320128) else (if s.val < 34 then 6856651239938048 else (if s.val < 35 then 109317946184135680 else 59729924530896896))) else (if s.val < 39 then (if s.val < 37 then 64237973641625600 else (if s.val < 38 then 67663945573335040 else 109326750875489280)) else (if s.val < 40 then 109326750878635008 else (if s.val < 41 then 59791557319983104 else 109326757321085952)))))) else (if s.val < 63 then (if s.val < 52 then (if s.val < 47 then (if s.val < 44 then (if s.val < 43 then 59791560541208576 else 64299559177682944) else (if s.val < 45 then 109336652925735936 else (if s.val < 46 then 59798157610975232 else 64302857712566272))) else (if s.val < 49 then (if s.val < 48 then 67681537759379456 else 16961136230488064) else (if s.val < 50 then 22538908307904512 else (if s.val < 51 then 64237926467239936 else 67618912912539648)))) else (if s.val < 57 then (if s.val < 54 then (if s.val < 53 then 52827057553408 else 16961136236779520) else (if s.val < 55 then 28174012744030208 else (if s.val < 56 then 67618947200974848 else 52811991613440))) else (if s.val < 60 then (if s.val < 58 then 16961150195423232 else (if s.val < 59 then 6886338053888000 else 37383395344384)) else (if s.val < 61 then 122942 else (if s.val < 62 then 7168 else 41821208175617))))) else (if s.val < 73 then (if s.val < 68 then (if s.val < 65 then (if s.val < 64 then 41821208101904 else 41821213349909) else (if s.val < 66 then 41828731643930 else (if s.val < 67 then 22600541058193408 else 22600546426902528))) else (if s.val < 70 then (if s.val < 69 then 129099847 else 129101895) else (if s.val < 71 then 8451072 else (if s.val < 72 then 67173438 else 41821301392400)))) else (if s.val < 78 then (if s.val < 75 then (if s.val < 74 then 41821240612885 else 41828757858330) else (if s.val < 76 then 28239953376925696 else (if s.val < 77 then 137572251728 else 137572254800))) else (if s.val < 81 then (if s.val < 79 then 137575400528 else (if s.val < 80 then 9736090624 else 69866683454)) else (if s.val < 82 then 79533514823 else (if s.val < 83 then 41922126174229 else 41863117596698))))))) else (if s.val < 126 then (if s.val < 105 then (if s.val < 94 then (if s.val < 89 then (if s.val < 86 then (if s.val < 85 then 149678677169284 else 140350) else (if s.val < 87 then 149678677174404 else (if s.val < 88 then 145825863 else 149678683465860))) else (if s.val < 91 then (if s.val < 90 then 151483663440 else 149686199658628) else (if s.val < 92 then 160684541361284 else (if s.val < 93 then 16961136230550528 else 59729924480615424)))) else (if s.val < 99 then (if s.val < 96 then (if s.val < 95 then 64237926440032256 else 67618912886384640) else (if s.val < 97 then 52827072265216 else (if s.val < 98 then 22600541121107968 else 28240016727693312))) else (if s.val < 102 then (if s.val < 100 then 6920422914349056 else (if s.val < 101 then 7168 else 41821208101888)) else (if s.val < 103 then 41821213349888 else (if s.val < 104 then 41828731643904 else 129101824))))) else (if s.val < 115 then (if s.val < 110 then (if s.val < 107 then (if s.val < 106 then 67196928 else 41821240557568) else (if s.val < 108 then 41828757798912 else (if s.val < 109 then 137572254720 else 137575268352))) else (if s.val < 112 then (if s.val < 111 then 79549257728 else 41863046234112) else (if s.val < 113 then 149678677174272 else (if s.val < 114 then 149678683324416 else 149686052716544)))) else (if s.val < 120 then (if s.val < 117 then (if s.val < 116 then 92455705860096 else 22538908343485456) else (if s.val < 118 then 28174049183029269 else (if s.val < 119 then 6923655888006170 else 41821208101888))) else (if s.val < 123 then (if s.val < 121 then 16903905736812545 else (if s.val < 122 then 107058176 else 41821240557568)) else (if s.val < 124 then 67196928 else (if s.val < 125 then 22538908347679760 else 110705611776)))))) else (if s.val < 147 then (if s.val < 136 then (if s.val < 131 then (if s.val < 128 then (if s.val < 127 then 115001524224 else 41863046234112) else (if s.val < 129 then 69866706944 else (if s.val < 130 then 79549257728 else 28174053477996565))) else (if s.val < 133 then (if s.val < 132 then 11077866812416 else 114466357351424) else (if s.val < 134 then 118865478549504 else (if s.val < 135 then 123264487653376 else 37383395344384)))) else (if s.val < 141 then (if s.val < 138 then (if s.val < 137 then 41821208212481 else 72651592783872) else (if s.val < 139 then 41821336028176 else (if s.val < 140 then 82548290050048 else 41952237115413))) else (if s.val < 144 then (if s.val < 142 then 92455705860096 else (if s.val < 143 then 72651592760382 else 82548274307143)) else (if s.val < 145 then 92448183370832 else (if s.val < 146 then 176003536185370 else 41821208216577))))) else (if s.val < 157 then (if s.val < 152 then (if s.val < 149 then (if s.val < 148 then 41821182903312 else 41800793348117) else (if s.val < 150 then 26419446967322 else (if s.val < 151 then 59729924431299600 else 64237871660292117))) else (if s.val < 154 then (if s.val < 153 then 67559523136597018 else 16903905736656958) else (if s.val < 155 then 22538908188352583 else (if s.val < 156 then 28173890331165776 else 16903905736672256)))) else (if s.val < 162 then (if s.val < 159 then (if s.val < 158 then 22538908209338368 else 28173917181007872) else (if s.val < 160 then 6933617053882368 else (if s.val < 161 then 109317946184207361 else 6935875191716996))) else (if s.val < 165 then (if s.val < 163 then 16903905736823808 else (if s.val < 164 then 182550098111514 else 16903905736825857)) else (if s.val < 166 then 6940148562422810 else (if s.val < 167 then 109317946184042497 else 6761052842900612)))))))) v.val
private def wp_5 (s : Fin 168) : ℕ := (if s.val < 84 then (if s.val < 42 then (if s.val < 21 then (if s.val < 10 then (if s.val < 5 then (if s.val < 2 then (if s.val < 1 then 5128915719997409234487292111880197 else 9717812081197980108738606892318726) else (if s.val < 3 then 9725417998097540418437535674400774 else (if s.val < 4 then 9725417998097540418437535674400774 else 9717812081197980108738606892318726))) else (if s.val < 7 then (if s.val < 6 then 5128915719997409234487292111880197 else 5518084474819203064965036728385541) else (if s.val < 8 then 4467201868519817847507400925380613 else (if s.val < 9 then 3517731336835064778299965768204293 else 2797705620611146281869349705744389)))) else (if s.val < 15 then (if s.val < 12 then (if s.val < 11 then 2435157461903191755278304968441861 else 7081098095278315839077100875153414) else (if s.val < 13 then 5723443957889940549537793558183942 else (if s.val < 14 then 4661152487726014765555660656476166 else 2656996383434069273172899299065861))) else (if s.val < 18 then (if s.val < 16 then 4010847598035991074478260815396869 else (if s.val < 17 then 6136698190172997844377958082412550 else 6394031310376369267916388556603398)) else (if s.val < 19 then 5235398370416577045441904289775622 else (if s.val < 20 then 3183071531226698333812967249805317 else 3183071531226698333812967249805317))))) else (if s.val < 31 then (if s.val < 26 then (if s.val < 23 then (if s.val < 22 then 5235398370416577045441904289775622 else 6394031310376369267916388556603398) else (if s.val < 24 then 6136698190172997844377958082412550 else (if s.val < 25 then 4010847598035991074478260815396869 else 2656996383434069273172899299065861))) else (if s.val < 28 then (if s.val < 27 then 4661152487726014765555660656476166 else 5723443957889940549537793558183942) else (if s.val < 29 then 7081098095278315839077100875153414 else (if s.val < 30 then 2435157461903191755278304968441861 else 2797705620611146281869349705744389)))) else (if s.val < 36 then (if s.val < 33 then (if s.val < 32 then 3517731336835064778299965768204293 else 4467201868519817847507400925380613) else (if s.val < 34 then 5518084474819203064965036728385541 else (if s.val < 35 then 6093598017781405895785030082363397 else 4141415568755982789503387040743428))) else (if s.val < 39 then (if s.val < 37 then 2866158733680620662208166245695491 else (if s.val < 38 then 1987676645280051537631568482795522 else 3345330806846973195444569313902597)) else (if s.val < 40 then 2663334609838825094827175771635717 else (if s.val < 41 then 2187965487264240653561466589282308 else 2229797989712788953080219924692997)))))) else (if s.val < 63 then (if s.val < 52 then (if s.val < 47 then (if s.val < 44 then (if s.val < 43 then 1811473165909146505476414195630084 else 1602310755216248795444482023620611) else (if s.val < 45 then 2053594506715093779931433294364677 else (if s.val < 46 then 1663158006996808214457830940344324 else 1469207409551280661161113805651971))) else (if s.val < 49 then (if s.val < 48 then 1383007150601866850107574189031426 else 4519175612037973488209329303584773) else (if s.val < 50 then 7240822142233711088909466186285061 else (if s.val < 51 then 4450722396209714512705693097656324 else 3616608092115325503398430677925892)))) else (if s.val < 57 then (if s.val < 54 then (if s.val < 53 then 1710061109428405110210164990935043 else 3617875792281552689273275510947845) else (if s.val < 55 then 6731226447408339967420616618803205 else (if s.val < 56 then 3463222324757437126245784438702083 else 1571887152900035250562375927988226))) else (if s.val < 60 then (if s.val < 58 then 3043629909590990409387031877648389 else (if s.val < 59 then 6467555028264626651844419577184261 else 1480616281878298506219103257100289)) else (if s.val < 61 then 1383007150601866850107574189031426 else (if s.val < 62 then 1480616281878298506219103257100289 else 6467555028264626651844419577184261))))) else (if s.val < 73 then (if s.val < 68 then (if s.val < 65 then (if s.val < 64 then 4833552994744495023140522303684613 else 3811826360712842125063823622668293) else (if s.val < 66 then 3043629909590990409387031877648389 else (if s.val < 67 then 4482413713199270843442418621087749 else 3811826360712842125063823622668293))) else (if s.val < 70 then (if s.val < 69 then 1469207409551280661161113805651971 else 1602310755216248795444482023620611) else (if s.val < 71 then 1571887152900035250562375927988226 else (if s.val < 72 then 3463222324757437126245784438702083 else 6731226447408339967420616618803205)))) else (if s.val < 78 then (if s.val < 75 then (if s.val < 74 then 4482413713199270843442418621087749 else 3617875792281552689273275510947845) else (if s.val < 76 then 4833552994744495023140522303684613 else (if s.val < 77 then 1663158006996808214457830940344324 else 1811473165909146505476414195630084))) else (if s.val < 81 then (if s.val < 79 then 2187965487264240653561466589282308 else (if s.val < 80 then 1710061109428405110210164990935043 else 3616608092115325503398430677925892)) else (if s.val < 82 then 4450722396209714512705693097656324 else (if s.val < 83 then 7240822142233711088909466186285061 else 4519175612037973488209329303584773))))))) else (if s.val < 126 then (if s.val < 105 then (if s.val < 94 then (if s.val < 89 then (if s.val < 86 then (if s.val < 85 then 2053594506715093779931433294364677 else 1987676645280051537631568482795522) else (if s.val < 87 then 2229797989712788953080219924692997 else (if s.val < 88 then 2866158733680620662208166245695491 else 2663334609838825094827175771635717))) else (if s.val < 91 then (if s.val < 90 then 4141415568755982789503387040743428 else 3345330806846973195444569313902597) else (if s.val < 92 then 6093598017781405895785030082363397 else (if s.val < 93 then 5629637826771244812965492856717317 else 5928803381723271367803062298083333)))) else (if s.val < 99 then (if s.val < 96 then (if s.val < 95 then 4806932315214725743119225643335685 else 3900561908773434599098590974443525) else (if s.val < 97 then 1966126605627934782625108948156420 else (if s.val < 98 then 5379910578737155314944723954696197 else 5502872695421769692502991424192517))) else (if s.val < 102 then (if s.val < 100 then 5884435601043880240598158106689541 else (if s.val < 101 then 1480616281878298506219103257100289 else 3681258281189450551866483726614532)) else (if s.val < 103 then 2895314718037627318645255707820036 else (if s.val < 104 then 2283039330638410242929962195615748 else 1173844743535755822298163468828674))))) else (if s.val < 115 then (if s.val < 110 then (if s.val < 107 then (if s.val < 106 then 1845699746622412770077155659874306 else 2539104799032616088231723162140675) else (if s.val < 108 then 1999085513980301147229801899098115 else (if s.val < 109 then 1339907018104850007235197676814339 else 1173844743535755822298163468828674))) else (if s.val < 112 then (if s.val < 111 then 2539104799032616088231723162140675 else 1845699746622412770077155659874306) else (if s.val < 113 then 1679637476889036851590292672872452 else (if s.val < 114 then 1484419228843282221813583441821699 else 1383007150601866850107574189031426)))) else (if s.val < 120 then (if s.val < 117 then (if s.val < 116 then 3681258281189450551866483726614532 else 9255119485177437647533539244113926) else (if s.val < 118 then 9267795993597571580777764625580038 else (if s.val < 119 then 9408505242863906785627103849086982 else 3681258281189450551866483726614532))) else (if s.val < 123 then (if s.val < 121 then 9408505242863906785627103849086982 else (if s.val < 122 then 1383007150601866850107574189031426 else 2539104799032616088231723162140675)) else (if s.val < 124 then 1845699746622412770077155659874306 else (if s.val < 125 then 9267795993597571580777764625580038 else 1484419228843282221813583441821699)))))) else (if s.val < 147 then (if s.val < 136 then (if s.val < 131 then (if s.val < 128 then (if s.val < 127 then 1173844743535755822298163468828674 else 1845699746622412770077155659874306) else (if s.val < 129 then 1999085513980301147229801899098115 else (if s.val < 130 then 2539104799032616088231723162140675 else 9255119485177437647533539244113926))) else (if s.val < 133 then (if s.val < 132 then 1966126605627934782625108948156420 else 1679637476889036851590292672872452) else (if s.val < 134 then 1339907018104850007235197676814339 else (if s.val < 135 then 1173844743535755822298163468828674 else 1480616281878298506219103257100289)))) else (if s.val < 141 then (if s.val < 138 then (if s.val < 137 then 5884435601043880240598158106689541 else 2283039330638410242929962195615748) else (if s.val < 139 then 5502872695421769692502991424192517 else (if s.val < 140 then 2895314718037627318645255707820036 else 5379910578737155314944723954696197))) else (if s.val < 144 then (if s.val < 142 then 3681258281189450551866483726614532 else (if s.val < 143 then 3900561908773434599098590974443525 else 4806932315214725743119225643335685)) else (if s.val < 145 then 5928803381723271367803062298083333 else (if s.val < 146 then 5629637826771244812965492856717317 else 6102471552640177705612794902085637))))) else (if s.val < 157 then (if s.val < 152 then (if s.val < 149 then (if s.val < 148 then 6088527415380489519406832865509381 else 6433328492281629548045211884584965) else (if s.val < 150 then 7267442822972406188549790072045573 else (if s.val < 151 then 8225786889515932220511992217075718 else 8215645696803366887289319552188422))) else (if s.val < 154 then (if s.val < 153 then 8658055884429192721061504027197446 else 8658055884429192721061504027197446) else (if s.val < 155 then 8215645696803366887289319552188422 else (if s.val < 156 then 8225786889515932220511992217075718 else 7267442822972406188549790072045573)))) else (if s.val < 162 then (if s.val < 159 then (if s.val < 158 then 6433328492281629548045211884584965 else 6088527415380489519406832865509381) else (if s.val < 160 then 6102471552640177705612794902085637 else (if s.val < 161 then 8235928089482060541878469737316358 else 8235928089482060541878469737316358))) else (if s.val < 165 then (if s.val < 163 then 8157333775237507809192656099082245 else (if s.val < 164 then 8157333775237507809192656099082245 else 9381884575423410689737156382949382)) else (if s.val < 166 then 9381884575423410689737156382949382 else (if s.val < 167 then 8673267666244484650286233369444358 else 8673267666244484650286233369444358))))))))
private def w_5_1 (s : Fin 168) : ℕ := (wp_5 s >>> 0) &&& 1048575
private def w_5_2 (s : Fin 168) : ℕ := (wp_5 s >>> 20) &&& 1048575
private def w_5_3 (s : Fin 168) : ℕ := (wp_5 s >>> 40) &&& 1048575
private def w_5_4 (s : Fin 168) : ℕ := (wp_5 s >>> 60) &&& 1048575
private def w_5_5 (s : Fin 168) : ℕ := (wp_5 s >>> 80) &&& 1048575
private def w_5_6 (s : Fin 168) : ℕ := (wp_5 s >>> 100) &&& 1048575
private lemma init_5_ok : ∀ v : Fin 6, initO1 5 v.val = (init_5 v).map st_5 := by decide
private lemma step_5_ok_b : ∀ a : Fin 11, ∀ b : Fin 16, (if h : 16 * a.val + b.val < 168 then let s : Fin 168 := ⟨16 * a.val + b.val, h⟩; decide (∀ v : Fin 6, stepO1 5 (st_5 s) v.val = (nxt_5 s v).map st_5) else true) = true := by decide
private lemma step_5_ok : ∀ s : Fin 168, ∀ v : Fin 6, stepO1 5 (st_5 s) v.val = (nxt_5 s v).map st_5 := by
  intro s
  have h := step_5_ok_b ⟨s.val / 16, by omega⟩ ⟨s.val % 16, by omega⟩
  have hlt : 16 * (s.val / 16) + s.val % 16 < 168 := by omega
  rw [dif_pos hlt] at h
  have hse : (⟨16 * (s.val / 16) + s.val % 16, hlt⟩ : Fin 168) = s := by ext; dsimp; omega
  rw [hse] at h
  exact of_decide_eq_true h
private lemma w_5_1_ok_b : ∀ a : Fin 11, ∀ b : Fin 16, (if h : 16 * a.val + b.val < 168 then let s : Fin 168 := ⟨16 * a.val + b.val, h⟩; decide (w_5_1 s = ∑ v : Fin 6, if (nxt_5 s v).isSome then 1 else 0) else true) = true := by decide
private lemma w_5_1_ok : ∀ s : Fin 168, w_5_1 s = ∑ v : Fin 6, if (nxt_5 s v).isSome then 1 else 0 := by
  intro s
  have h := w_5_1_ok_b ⟨s.val / 16, by omega⟩ ⟨s.val % 16, by omega⟩
  have hlt : 16 * (s.val / 16) + s.val % 16 < 168 := by omega
  rw [dif_pos hlt] at h
  have hse : (⟨16 * (s.val / 16) + s.val % 16, hlt⟩ : Fin 168) = s := by ext; dsimp; omega
  rw [hse] at h
  exact of_decide_eq_true h
private lemma w_5_2_ok_b : ∀ a : Fin 11, ∀ b : Fin 16, (if h : 16 * a.val + b.val < 168 then let s : Fin 168 := ⟨16 * a.val + b.val, h⟩; decide (w_5_2 s = ∑ v : Fin 6, Option.elim (nxt_5 s v) 0 w_5_1) else true) = true := by decide
private lemma w_5_2_ok : ∀ s : Fin 168, w_5_2 s = ∑ v : Fin 6, Option.elim (nxt_5 s v) 0 w_5_1 := by
  intro s
  have h := w_5_2_ok_b ⟨s.val / 16, by omega⟩ ⟨s.val % 16, by omega⟩
  have hlt : 16 * (s.val / 16) + s.val % 16 < 168 := by omega
  rw [dif_pos hlt] at h
  have hse : (⟨16 * (s.val / 16) + s.val % 16, hlt⟩ : Fin 168) = s := by ext; dsimp; omega
  rw [hse] at h
  exact of_decide_eq_true h
private lemma w_5_3_ok_b : ∀ a : Fin 11, ∀ b : Fin 16, (if h : 16 * a.val + b.val < 168 then let s : Fin 168 := ⟨16 * a.val + b.val, h⟩; decide (w_5_3 s = ∑ v : Fin 6, Option.elim (nxt_5 s v) 0 w_5_2) else true) = true := by decide
private lemma w_5_3_ok : ∀ s : Fin 168, w_5_3 s = ∑ v : Fin 6, Option.elim (nxt_5 s v) 0 w_5_2 := by
  intro s
  have h := w_5_3_ok_b ⟨s.val / 16, by omega⟩ ⟨s.val % 16, by omega⟩
  have hlt : 16 * (s.val / 16) + s.val % 16 < 168 := by omega
  rw [dif_pos hlt] at h
  have hse : (⟨16 * (s.val / 16) + s.val % 16, hlt⟩ : Fin 168) = s := by ext; dsimp; omega
  rw [hse] at h
  exact of_decide_eq_true h
private lemma w_5_4_ok_b : ∀ a : Fin 11, ∀ b : Fin 16, (if h : 16 * a.val + b.val < 168 then let s : Fin 168 := ⟨16 * a.val + b.val, h⟩; decide (w_5_4 s = ∑ v : Fin 6, Option.elim (nxt_5 s v) 0 w_5_3) else true) = true := by decide
private lemma w_5_4_ok : ∀ s : Fin 168, w_5_4 s = ∑ v : Fin 6, Option.elim (nxt_5 s v) 0 w_5_3 := by
  intro s
  have h := w_5_4_ok_b ⟨s.val / 16, by omega⟩ ⟨s.val % 16, by omega⟩
  have hlt : 16 * (s.val / 16) + s.val % 16 < 168 := by omega
  rw [dif_pos hlt] at h
  have hse : (⟨16 * (s.val / 16) + s.val % 16, hlt⟩ : Fin 168) = s := by ext; dsimp; omega
  rw [hse] at h
  exact of_decide_eq_true h
private lemma w_5_5_ok_b : ∀ a : Fin 11, ∀ b : Fin 16, (if h : 16 * a.val + b.val < 168 then let s : Fin 168 := ⟨16 * a.val + b.val, h⟩; decide (w_5_5 s = ∑ v : Fin 6, Option.elim (nxt_5 s v) 0 w_5_4) else true) = true := by decide
private lemma w_5_5_ok : ∀ s : Fin 168, w_5_5 s = ∑ v : Fin 6, Option.elim (nxt_5 s v) 0 w_5_4 := by
  intro s
  have h := w_5_5_ok_b ⟨s.val / 16, by omega⟩ ⟨s.val % 16, by omega⟩
  have hlt : 16 * (s.val / 16) + s.val % 16 < 168 := by omega
  rw [dif_pos hlt] at h
  have hse : (⟨16 * (s.val / 16) + s.val % 16, hlt⟩ : Fin 168) = s := by ext; dsimp; omega
  rw [hse] at h
  exact of_decide_eq_true h
private lemma w_5_6_ok_b : ∀ a : Fin 11, ∀ b : Fin 16, (if h : 16 * a.val + b.val < 168 then let s : Fin 168 := ⟨16 * a.val + b.val, h⟩; decide (w_5_6 s = ∑ v : Fin 6, Option.elim (nxt_5 s v) 0 w_5_5) else true) = true := by decide
private lemma w_5_6_ok : ∀ s : Fin 168, w_5_6 s = ∑ v : Fin 6, Option.elim (nxt_5 s v) 0 w_5_5 := by
  intro s
  have h := w_5_6_ok_b ⟨s.val / 16, by omega⟩ ⟨s.val % 16, by omega⟩
  have hlt : 16 * (s.val / 16) + s.val % 16 < 168 := by omega
  rw [dif_pos hlt] at h
  have hse : (⟨16 * (s.val / 16) + s.val % 16, hlt⟩ : Fin 168) = s := by ext; dsimp; omega
  rw [hse] at h
  exact of_decide_eq_true h
private lemma a_5_val : a 5 = 38768 := by
  have htot : (∑ v : Fin 6, Option.elim (init_5 v) 0 w_5_6) = 38768 := by decide
  rw [← htot]
  exact a_eq_dfa_sum 5 168 st_5 init_5 nxt_5 w_5_1 w_5_2 w_5_3 w_5_4 w_5_5 w_5_6 init_5_ok step_5_ok w_5_1_ok w_5_2_ok w_5_3_ok w_5_4_ok w_5_5_ok w_5_6_ok
private def st_6 (s : Fin 239) : DState := unpackState (if s.val < 119 then (if s.val < 59 then (if s.val < 29 then (if s.val < 14 then (if s.val < 7 then (if s.val < 3 then (if s.val < 1 then 4128768 else (if s.val < 2 then 1065172729969 else 1030846415090)) else (if s.val < 5 then (if s.val < 4 then 962193785331 else 824888525812) else (if s.val < 6 then 550278006773 else 4038))) else (if s.val < 10 then (if s.val < 8 then 16777281 else (if s.val < 9 then 16777282 else 16777283)) else (if s.val < 12 then (if s.val < 11 then 16777284 else 16777285) else (if s.val < 13 then 70 else 54264034)))) else (if s.val < 21 then (if s.val < 17 then (if s.val < 15 then 54001891 else (if s.val < 16 then 53477604 else 52429029)) else (if s.val < 19 then (if s.val < 18 then 198 else 4063232) else (if s.val < 20 then 1065155952721 else 121111011))) else (if s.val < 25 then (if s.val < 23 then (if s.val < 22 then 120586724 else 119538149) else (if s.val < 24 then 454 else 3932160)) else (if s.val < 27 then (if s.val < 26 then 1030796083281 else 1030796083410) else (if s.val < 28 then 254804964 else 253756389))))) else (if s.val < 44 then (if s.val < 36 then (if s.val < 32 then (if s.val < 30 then 966 else (if s.val < 31 then 3670016 else 962076344401)) else (if s.val < 34 then (if s.val < 33 then 962076344530 else 962076344787) else (if s.val < 35 then 522192869 else 1990))) else (if s.val < 40 then (if s.val < 38 then (if s.val < 37 then 3145728 else 824636866641) else (if s.val < 39 then 824636866770 else 824636867027)) else (if s.val < 42 then (if s.val < 41 then 824636867540 else 2097152) else (if s.val < 43 then 549757911041 else 549757911042)))) else (if s.val < 51 then (if s.val < 47 then (if s.val < 45 then 549757911043 else (if s.val < 46 then 549757911044 else 549757911045)) else (if s.val < 49 then (if s.val < 48 then 4063265 else 3932194) else (if s.val < 50 then 3670051 else 3145764))) else (if s.val < 55 then (if s.val < 53 then (if s.val < 52 then 2097189 else 4063233) else (if s.val < 54 then 3932161 else 3932162)) else (if s.val < 57 then (if s.val < 56 then 3670017 else 3670018) else (if s.val < 58 then 3670019 else 3145729)))))) else (if s.val < 89 then (if s.val < 74 then (if s.val < 66 then (if s.val < 62 then (if s.val < 60 then 3145730 else (if s.val < 61 then 3145731 else 3145732)) else (if s.val < 64 then (if s.val < 63 then 2097153 else 2097154) else (if s.val < 65 then 2097155 else 2097156))) else (if s.val < 70 then (if s.val < 68 then (if s.val < 67 then 2097157 else 1065155952641) else (if s.val < 69 then 1030796083250 else 70779171)) else (if s.val < 72 then (if s.val < 71 then 70254884 else 69206309) else (if s.val < 73 then 262 else 1030796083201)))) else (if s.val < 81 then (if s.val < 77 then (if s.val < 75 then 962076344371 else (if s.val < 76 then 137364004 else 136315429)) else (if s.val < 79 then (if s.val < 78 then 518 else 962076344321) else (if s.val < 80 then 824636866612 else 270533669))) else (if s.val < 85 then (if s.val < 83 then (if s.val < 82 then 1030 else 824636866561) else (if s.val < 84 then 549757911093 else 2054)) else (if s.val < 87 then (if s.val < 86 then 65 else 65536) else (if s.val < 88 then 16777329 else 50331842))))) else (if s.val < 104 then (if s.val < 96 then (if s.val < 92 then (if s.val < 90 then 50331843 else (if s.val < 91 then 50331844 else 50331845)) else (if s.val < 94 then (if s.val < 93 then 1030796083202 else 962076344322) else (if s.val < 95 then 824636866562 else 66))) else (if s.val < 100 then (if s.val < 98 then (if s.val < 97 then 194 else 131072) else (if s.val < 99 then 34359869521 else 50331890)) else (if s.val < 102 then (if s.val < 101 then 117440963 else 117440964) else (if s.val < 103 then 117440965 else 962076344323)))) else (if s.val < 111 then (if s.val < 107 then (if s.val < 105 then 824636866563 else (if s.val < 106 then 67 else 195)) else (if s.val < 109 then (if s.val < 108 then 451 else 262144) else (if s.val < 110 then 68719738961 else 68719739090))) else (if s.val < 115 then (if s.val < 113 then (if s.val < 112 then 117441011 else 251659204) else (if s.val < 114 then 251659205 else 824636866564)) else (if s.val < 117 then (if s.val < 116 then 68 else 196) else (if s.val < 118 then 452 else 964))))))) else (if s.val < 179 then (if s.val < 149 then (if s.val < 134 then (if s.val < 126 then (if s.val < 122 then (if s.val < 120 then 524288 else (if s.val < 121 then 137439477841 else 137439477970)) else (if s.val < 124 then (if s.val < 123 then 137439478227 else 251659252) else (if s.val < 125 then 520095685 else 69))) else (if s.val < 130 then (if s.val < 128 then (if s.val < 127 then 81 else 197) else (if s.val < 129 then 210 else 453)) else (if s.val < 132 then (if s.val < 131 then 467 else 965) else (if s.val < 133 then 980 else 1989)))) else (if s.val < 141 then (if s.val < 137 then (if s.val < 135 then 2005 else (if s.val < 136 then 1065155952657 else 37486754)) else (if s.val < 139 then (if s.val < 138 then 37224611 else 36700324) else (if s.val < 140 then 35651749 else 134))) else (if s.val < 145 then (if s.val < 143 then (if s.val < 142 then 1030796083218 else 962076344339) else (if s.val < 144 then 824636866580 else 549757911061)) else (if s.val < 147 then (if s.val < 146 then 17 else 33554562) else (if s.val < 148 then 33554563 else 33554564))))) else (if s.val < 164 then (if s.val < 156 then (if s.val < 152 then (if s.val < 150 then 33554565 else (if s.val < 151 then 130 else 18)) else (if s.val < 154 then (if s.val < 153 then 67109123 else 67109124) else (if s.val < 155 then 67109125 else 131))) else (if s.val < 160 then (if s.val < 158 then (if s.val < 157 then 259 else 19) else (if s.val < 159 then 134218244 else 134218245)) else (if s.val < 162 then (if s.val < 161 then 132 else 260) else (if s.val < 163 then 516 else 20)))) else (if s.val < 171 then (if s.val < 167 then (if s.val < 165 then 268436485 else (if s.val < 166 then 133 else 261)) else (if s.val < 169 then (if s.val < 168 then 517 else 1029) else (if s.val < 170 then 21 else 1030846415058))) else (if s.val < 175 then (if s.val < 173 then (if s.val < 172 then 962193785299 else 824888525780) else (if s.val < 174 then 550278006741 else 33)) else (if s.val < 177 then (if s.val < 176 then 1065172729953 else 131073) else (if s.val < 178 then 34 else 34359869441)))))) else (if s.val < 209 then (if s.val < 194 then (if s.val < 186 then (if s.val < 182 then (if s.val < 180 then 1030846415074 else (if s.val < 181 then 262145 else 262146)) else (if s.val < 184 then (if s.val < 183 then 35 else 68719738881) else (if s.val < 185 then 68719738882 else 962193785315))) else (if s.val < 190 then (if s.val < 188 then (if s.val < 187 then 524289 else 524290) else (if s.val < 189 then 524291 else 36)) else (if s.val < 192 then (if s.val < 191 then 137439477761 else 137439477762) else (if s.val < 193 then 137439477763 else 824888525796)))) else (if s.val < 201 then (if s.val < 197 then (if s.val < 195 then 1048576 else (if s.val < 196 then 1048577 else 1048578)) else (if s.val < 199 then (if s.val < 198 then 1048579 else 1048580) else (if s.val < 200 then 37 else 16777313))) else (if s.val < 205 then (if s.val < 203 then (if s.val < 202 then 274878955521 else 50331874) else (if s.val < 204 then 274878955522 else 117440995)) else (if s.val < 207 then (if s.val < 206 then 274878955523 else 251659236) else (if s.val < 208 then 274878955524 else 274878955601))))) else (if s.val < 224 then (if s.val < 216 then (if s.val < 212 then (if s.val < 210 then 274878955730 else (if s.val < 211 then 274878955987 else 274878956500)) else (if s.val < 214 then (if s.val < 213 then 520095717 else 16777297) else (if s.val < 215 then 50331858 else 117440979))) else (if s.val < 220 then (if s.val < 218 then (if s.val < 217 then 251659220 else 520095701) else (if s.val < 219 then 54264050 else 121111027)) else (if s.val < 222 then (if s.val < 221 then 254804980 else 522192885) else (if s.val < 223 then 1065155952753 else 1030796083442)))) else (if s.val < 231 then (if s.val < 227 then (if s.val < 225 then 962076344819 else (if s.val < 226 then 824636867572 else 1065155952673)) else (if s.val < 229 then (if s.val < 228 then 1030796083234 else 962076344355) else (if s.val < 230 then 824636866596 else 549757911077))) else (if s.val < 235 then (if s.val < 233 then (if s.val < 232 then 20840545 else 549757913045) else (if s.val < 234 then 1065155952689 else 520095733)) else (if s.val < 237 then (if s.val < 236 then 1065172729937 else 550278006757) else (if s.val < 238 then 20840561 else 549757913077))))))))
private def init_6 (v : Fin 7) : Option (Fin 239) := (if v.val < 3 then (if v.val < 1 then some ⟨0, by decide⟩ else (if v.val < 2 then some ⟨1, by decide⟩ else some ⟨2, by decide⟩)) else (if v.val < 5 then (if v.val < 4 then some ⟨3, by decide⟩ else some ⟨4, by decide⟩) else (if v.val < 6 then some ⟨5, by decide⟩ else some ⟨6, by decide⟩)))
private def nxt_6 (s : Fin 239) (v : Fin 7) : Option (Fin 239) := unpackNxt 239 (if s.val < 119 then (if s.val < 59 then (if s.val < 29 then (if s.val < 14 then (if s.val < 7 then (if s.val < 3 then (if s.val < 1 then 15001502464145891328 else (if s.val < 2 then 20771744989646424065 else 27696036020229263379)) else (if s.val < 5 then (if s.val < 4 then 34620327026152728601 else 41544586196685979679) else (if s.val < 6 then 8077251054656329765 else 52967921521044522))) else (if s.val < 10 then (if s.val < 8 then 58602923987353601 else (if s.val < 9 then 58602923987358739 else 58602923993651225)) else (if s.val < 12 then (if s.val < 11 then 58602932585685023 else 58615030437964837) else (if s.val < 13 then 75507931386281002 else 84244412770152419347)))) else (if s.val < 21 then (if s.val < 17 then (if s.val < 15 then 90014655295633041433 else (if s.val < 16 then 94630849293482802207 else 98092971719038946341)) else (if s.val < 19 then (if s.val < 18 then 75507931386260522 else 15001502464145971200) else (if s.val < 20 then 20856270026641072215 else 90014655295672887321))) else (if s.val < 25 then (if s.val < 23 then (if s.val < 22 then 94630849293521599519 else 98092971719075646501) else (if s.val < 24 then 75507931365289002 else 15001502464237197312)) else (if s.val < 27 then (if s.val < 26 then 20856270026649460823 else 27786196059708034146) else (if s.val < 28 then 94630849342913723423 else 98092971766320286757))))) else (if s.val < 44 then (if s.val < 36 then (if s.val < 32 then (if s.val < 30 then 75507909890452522 else (if s.val < 31 then 15001502567316412416 else 20856270044903071831)) else (if s.val < 34 then (if s.val < 33 then 27786196067224226914 else 34716122092774996077) else (if s.val < 35 then 98093030040436558885 else 75485919657897002))) else (if s.val < 40 then (if s.val < 38 then (if s.val < 37 then 15001618016037328896 else 20856298632205394007) else (if s.val < 39 then 27786213659410271330 else 34716128689844762733)) else (if s.val < 42 then (if s.val < 41 then 41646048125841958008 else 15129970605417388032) else (if s.val < 43 then 20896831028851768320 else 27816612956925459456)))) else (if s.val < 51 then (if s.val < 47 then (if s.val < 45 then 34736394908587916288 else (if s.val < 46 then 41656191129205472256 else 8222593395513752576)) else (if s.val < 49 then (if s.val < 48 then 162719711116959817728 else 84244412770228895744) else (if s.val < 50 then 90014655368589737984 else 94630919599890104320))) else (if s.val < 55 then (if s.val < 53 then (if s.val < 52 then 98161583378074173440 else 162730981121892435968) else (if s.val < 54 then 162730981121896630272 else 84337953811092996096)) else (if s.val < 57 then (if s.val < 56 then 162730981130486564864 else 84337953815387963392) else (if s.val < 58 then 90108196336428908544 else 162730994324626098176)))))) else (if s.val < 89 then (if s.val < 74 then (if s.val < 66 then (if s.val < 62 then (if s.val < 60 then 84337962611480985600 else (if s.val < 61 then 90108200734475419648 else 94725517182297440256)) else (if s.val < 64 then (if s.val < 63 then 162749008723135580160 else 84351473410363097088) else (if s.val < 65 then 90117207933730160640 else 94730020781924810752))) else (if s.val < 70 then (if s.val < 68 then (if s.val < 67 then 98189730875745239040 else 20856270026641112064) else (if s.val < 69 then 27696036020405533696 else 90014655295672811520)) else (if s.val < 72 then (if s.val < 71 then 94630849293521518592 else 98092971719075561472) else (if s.val < 73 then 75507931365244928 else 20856270026649500672)))) else (if s.val < 81 then (if s.val < 77 then (if s.val < 75 then 34620327206648413184 else (if s.val < 76 then 94630849342815076352 else 98092971766220587008)) else (if s.val < 79 then (if s.val < 78 then 75507909844271104 else 20856270044903111680) else (if s.val < 80 then 41544771018893163520 else 98093029927593967616))) else (if s.val < 85 then (if s.val < 83 then (if s.val < 82 then 75485871293333504 else 20856298632205433856) else (if s.val < 84 then 8266503491880614912 else 52917295621603328)) else (if s.val < 87 then (if s.val < 86 then 179287 else 8192) else (if s.val < 88 then 58602923987484673 else 58602923987374099))))) else (if s.val < 104 then (if s.val < 96 then (if s.val < 92 then (if s.val < 90 then 58602923993671705 else (if s.val < 91 then 58602932585708575 else 58615030437989413)) else (if s.val < 94 then (if s.val < 93 then 27786196059738471424 else 27786196067254664192) else (if s.val < 95 then 27786213659440708608 else 186827874))) else (if s.val < 100 then (if s.val < 98 then (if s.val < 97 then 186829922 else 9525248) else (if s.val < 99 then 93413463 else 58602924124688403)) else (if s.val < 102 then (if s.val < 101 then 58602924033517593 else 58602932624505887) else (if s.val < 103 then 58615030474689573 else 34716122113194982400)))) else (if s.val < 111 then (if s.val < 107 then (if s.val < 105 then 34716128710264749056 else (if s.val < 106 then 196685780077 else 196685783149)) else (if s.val < 109 then (if s.val < 108 then 196688928877 else 10838169600) else (if s.val < 110 then 96738566231 else 108552883298))) else (if s.val < 115 then (if s.val < 113 then (if s.val < 112 then 58603069993150489 else 58602982016629791) else (if s.val < 114 then 58615077719329829 else 41646058030043888640)) else (if s.val < 117 then (if s.val < 116 then 209110343806072 else 209110343810168) else (if s.val < 118 then 209110348004472 else 209114642971768))))))) else (if s.val < 179 then (if s.val < 149 then (if s.val < 134 then (if s.val < 126 then (if s.val < 122 then (if s.val < 120 then 12208545290240 else (if s.val < 121 then 100170550304855 else 112266255109218)) else (if s.val < 124 then (if s.val < 123 then 124365189527661 else 58760136953462815) else (if s.val < 125 then 58673351835601957 else 225398996990103747))) else (if s.val < 130 then (if s.val < 128 then (if s.val < 127 then 205911 else 225398996990109891) else (if s.val < 129 then 212962402 else 225398996997449923)) else (if s.val < 132 then (if s.val < 131 then 220233578605 else 225399005587384515) else (if s.val < 133 then 227731105244280 else 225408901192034499)))) else (if s.val < 141 then (if s.val < 137 then (if s.val < 135 then 240050003402507459 else (if s.val < 136 then 20856270026641201152 else 84244412770152419328)) else (if s.val < 139 then (if s.val < 138 then 90014655295633041408 else 94630849293482802176) else (if s.val < 140 then 98092971719038946304 else 75507931386260480))) else (if s.val < 145 then (if s.val < 143 then (if s.val < 142 then 27786196059828648960 else 34716122204463037440) else (if s.val < 144 then 41646150389020621824 else 8316043087781690368)) else (if s.val < 147 then (if s.val < 146 then 8192 else 58602923987374080) else (if s.val < 148 then 58602923993671680 else 58602932585708544))))) else (if s.val < 164 then (if s.val < 156 then (if s.val < 152 then (if s.val < 150 then 58615030437989376 else (if s.val < 151 then 186829824 else 93453312)) else (if s.val < 154 then (if s.val < 153 then 58602924033441792 else 58602932624424960) else (if s.val < 155 then 58615030474604544 else 196685783040))) else (if s.val < 160 then (if s.val < 158 then (if s.val < 157 then 196688740352 else 108583320576) else (if s.val < 159 then 58602981917982720 else 58615077619630080)) else (if s.val < 162 then (if s.val < 161 then 209110343810048 else 209110347808768) else (if s.val < 163 then 209114441449472 else 124385609513984)))) else (if s.val < 171 then (if s.val < 167 then (if s.val < 165 then 58673238993010688 else (if s.val < 166 then 225398996990109696 else 225398996997242880)) else (if s.val < 169 then (if s.val < 168 then 225399005373267968 else 225408679787102208) else (if s.val < 170 then 140883864197397504 else 27696036020455755795))) else (if s.val < 175 then (if s.val < 173 then (if s.val < 172 then 34620327258080962585 else 41544823691197579295) else (if s.val < 174 then 8320445434534336549 else 58602923987374080)) else (if s.val < 177 then (if s.val < 176 then 20771744989646650369 else 154290176) else (if s.val < 178 then 58602924033441792 else 93453312)))))) else (if s.val < 209 then (if s.val < 194 then (if s.val < 186 then (if s.val < 182 then (if s.val < 180 then 27696036020460998675 else (if s.val < 181 then 159072274432 else 164441882624)) else (if s.val < 184 then (if s.val < 183 then 58602981917982720 else 96738606080) else (if s.val < 185 then 108583320576 else 34620327263449671705))) else (if s.val < 190 then (if s.val < 188 then (if s.val < 187 then 163994894747648 else 169493527527424) else (if s.val < 189 then 174992000024576 else 58673238993010688)) else (if s.val < 192 then (if s.val < 191 then 100170550344704 else 112266285546496) else (if s.val < 193 then 124385609513984 else 41544829188755718175)))) else (if s.val < 201 then (if s.val < 197 then (if s.val < 195 then 13638456148318208 else (if s.val < 196 then 169062175060674560 else 174692775181156352)) else (if s.val < 199 then (if s.val < 198 then 180323375141355520 else 185953804535988224) else (if s.val < 200 then 52917295621603328 else 58602923987536897))) else (if s.val < 205 then (if s.val < 203 then (if s.val < 202 then 103711549282188288 else 58602924175069203) else (if s.val < 204 then 116097548876381184 else 58603116233304089)) else (if s.val < 207 then (if s.val < 206 then 128483572059339776 else 58799794598001695) else (if s.val < 208 then 140883864197397504 else 103711549282148439))))) else (if s.val < 224 then (if s.val < 216 then (if s.val < 212 then (if s.val < 210 then 116097548845943906 else (if s.val < 211 then 128483551639353453 else 140873959995466872)) else (if s.val < 214 then (if s.val < 213 then 260209435160431653 else 58602923987542017) else (if s.val < 215 then 58602923950624787 else 58602892825749529))) else (if s.val < 220 then (if s.val < 218 then (if s.val < 217 then 58577618023251999 else 39451619706837029) else (if s.val < 219 then 84244412770083164179 else 90014655219367962649)) else (if s.val < 222 then (if s.val < 221 then 94630766804315701279 else 98005128413990393893) else (if s.val < 223 then 20771744989646424151 else 27696036020229344354)))) else (if s.val < 231 then (if s.val < 227 then (if s.val < 225 then 34620327026240895085 else (if s.val < 226 then 41544586292342416504 else 20771744989646442496)) else (if s.val < 229 then (if s.val < 228 then 27696036020254538752 else 34620327058472041472) else (if s.val < 230 then 41544625883358297088 else 8332931586384329728))) else (if s.val < 235 then (if s.val < 233 then (if s.val < 232 then 162719711116959918081 else 8335270333600974019) else (if s.val < 234 then 20771744989646663680 else 266883400889047077)) else (if s.val < 237 then (if s.val < 236 then 20771744989646665729 else 8339585732950661157) else (if s.val < 238 then 162719711116959680513 else 8077439254934013123)))))))) v.val
private def wp_6 (s : Fin 239) : ℕ := (if s.val < 119 then (if s.val < 59 then (if s.val < 29 then (if s.val < 14 then (if s.val < 7 then (if s.val < 3 then (if s.val < 1 then 12675241370370553327720469295529990 else (if s.val < 2 then 23152375958005551814067418578288647 else 23142234776173325774905436126838791)) else (if s.val < 5 then (if s.val < 4 then 23163784852093245941407077779898375 else 23142234776173325774905436126838791) else (if s.val < 6 then 23152375958005551814067418578288647 else 12675241370370553327720469295529990))) else (if s.val < 10 then (if s.val < 8 then 13442169973837185206428792296308742 else (if s.val < 9 then 11252936915761871146603945526296582 else 9176524787703243299641670219333638)) else (if s.val < 12 then (if s.val < 11 then 7399278265371557560225208219992070 else 6102471424494009697582577516281862) else (if s.val < 13 then 5467378340797796633863300703059974 else 17303434643885805651244033833435143)))) else (if s.val < 21 then (if s.val < 17 then (if s.val < 15 then 14330793315396633703397310181933063 else (if s.val < 16 then 11839859332260022253783675448590343 else 9920635900390358452748811875909639)) else (if s.val < 19 then (if s.val < 18 then 5856547179035507758339091425394694 else 10194448579946503752564993404436486) else (if s.val < 20 then 14561505860037905909415942816792583 else 15642812004580408562053232773300231))) else (if s.val < 25 then (if s.val < 23 then (if s.val < 22 then 12954124484286856902150434409414663 else 10903065360979232960922795083038727) else (if s.val < 24 then 6773058793905402196416686755676166 else 8219448480563305002981825501462534)) else (if s.val < 27 then (if s.val < 26 then 12449599466815834102034012347301895 else 14700947428480854712353808710631431) else (if s.val < 28 then 14700947428480854712353808710631431 else 12449599466815834102034012347301895))))) else (if s.val < 44 then (if s.val < 36 then (if s.val < 32 then (if s.val < 30 then 8219448480563305002981825501462534 else (if s.val < 31 then 6773058793905402196416686755676166 else 10903065360979232960922795083038727)) else (if s.val < 34 then (if s.val < 33 then 12954124484286856902150434409414663 else 15642812004580408562053232773300231) else (if s.val < 35 then 14561505860037905909415942816792583 else 10194448579946503752564993404436486))) else (if s.val < 40 then (if s.val < 38 then (if s.val < 37 then 5856547179035507758339091425394694 else 9920635900390358452748811875909639) else (if s.val < 39 then 11839859332260022253783675448590343 else 14330793315396633703397310181933063)) else (if s.val < 42 then (if s.val < 41 then 17303434643885805651244033833435143 else 5467378340797796633863300703059974) else (if s.val < 43 then 6102471424494009697582577516281862 else 7399278265371557560225208219992070)))) else (if s.val < 51 then (if s.val < 47 then (if s.val < 45 then 9176524787703243299641670219333638 else (if s.val < 46 then 11252936915761871146603945526296582 else 13442169973837185206428792296308742)) else (if s.val < 49 then (if s.val < 48 then 15291672685558472445089877140176902 else 10809259094460770487587839081971717) else (if s.val < 50 then 7790982316558064218787071719899140 else 5649919972828924845080932200218627))) else (if s.val < 55 then (if s.val < 53 then (if s.val < 52 then 4083103487611827900203939000221698 else 8546502319706128322213004770803718) else (if s.val < 54 then 6906162075497270762229790673993734 else 5715837834263974004913123186704389)) else (if s.val < 57 then (if s.val < 56 then 5698090774217841553849650250776582 else 4668758209988428189398843225276421) else (if s.val < 58 then 4095779981524861221457845284765700 else 4934964930332607187155568088317958)))))) else (if s.val < 89 then (if s.val < 74 then (if s.val < 66 then (if s.val < 62 then (if s.val < 60 then 4008312098571612576809846792257541 else (if s.val < 61 then 3499984072480356978939732524269572 else 3237580332951096175201051293515779)) else (if s.val < 64 then (if s.val < 63 then 4621855152287111983670785598291974 else 3745908361460212635676858815348741) else (if s.val < 65 then 3269271611254998608141438032019460 else 3024614986173564419940965244993539))) else (if s.val < 70 then (if s.val < 68 then (if s.val < 67 then 2934611782677023144213719780687874 else 11165469145238758313773693117923334) else (if s.val < 69 then 17663447564257457868208947828097030 else 11287163471087662917488748260229125)) else (if s.val < 72 then (if s.val < 71 then 9359066481389624051796221705060357 else 7807461808210974902808726237872133) else (if s.val < 73 then 3903097099961593050256140875595780 else 9053562752016686506391762648432646)))) else (if s.val < 81 then (if s.val < 77 then (if s.val < 75 then 16386923087044355166349159754104838 else (if s.val < 76 then 8891303292639564853602062106099716 else 7427166530219482411760528501243908)) else (if s.val < 79 then (if s.val < 78 then 3554493094229364670697649587879939 else 7507028646180085365280545384169478) else (if s.val < 80 then 15639009018929774407431325668605958 else 7190115807530491780353307247116291))) else (if s.val < 85 then (if s.val < 83 then (if s.val < 82 then 3335189483570349015598278916440066 else 6524599185591210857106562177040390) else (if s.val < 84 then 15270122564908263518098033648599046 else 3155183052398744307243681461567489)) else (if s.val < 87 then (if s.val < 86 then 2934611782677023144213719780687874 else 3155183052398744307243681461567489) else (if s.val < 88 then 15270122564908263518098033648599046 else 11971694982594482621561675632869382))))) else (if s.val < 104 then (if s.val < 96 then (if s.val < 92 then (if s.val < 90 then 9763447163097894634406624572211206 else (if s.val < 91 then 7887323872187738789845580757598214 else 6524599185591210857106562177040390)) else (if s.val < 94 then (if s.val < 93 then 10748411968408571248415714019639302 else 9001589024214573438212339718422534) else (if s.val < 95 then 7887323872187738789845580757598214 else 3024614986173564419940965244993539))) else (if s.val < 100 then (if s.val < 98 then (if s.val < 97 then 3237580332951096175201051293515779 else 3335189483570349015598278916440066) else (if s.val < 99 then 7190115807530491780353307247116291 else 15639009018929774407431325668605958)) else (if s.val < 102 then (if s.val < 101 then 11075465852281669493062547163578374 else 9001589024214573438212339718422534) else (if s.val < 103 then 7507028646180085365280545384169478 else 11075465852281669493062547163578374)))) else (if s.val < 111 then (if s.val < 107 then (if s.val < 105 then 9763447163097894634406624572211206 else (if s.val < 106 then 3269271611254998608141438032019460 else 3499984072480356978939732524269572)) else (if s.val < 109 then (if s.val < 108 then 4095779981524861221457845284765700 else 3554493094229364670697649587879939) else (if s.val < 110 then 7427166530219482411760528501243908 else 8891303292639564853602062106099716))) else (if s.val < 115 then (if s.val < 113 then (if s.val < 112 then 16386923087044355166349159754104838 else 10748411968408571248415714019639302) else (if s.val < 114 then 9053562752016686506391762648432646 else 11971694982594482621561675632869382)) else (if s.val < 117 then (if s.val < 116 then 3745908361460212635676858815348741 else 4008312098571612576809846792257541) else (if s.val < 118 then 4668758209988428189398843225276421 else 5715837834263974004913123186704389))))))) else (if s.val < 179 then (if s.val < 149 then (if s.val < 134 then (if s.val < 126 then (if s.val < 122 then (if s.val < 120 then 3903097099961593050256140875595780 else (if s.val < 121 then 7807461808210974902808726237872133 else 9359066481389624051796221705060357)) else (if s.val < 124 then (if s.val < 123 then 11287163471087662917488748260229125 else 17663447564257457868208947828097030) else (if s.val < 125 then 11165469145238758313773693117923334 else 4621855152287111983670785598291974))) else (if s.val < 130 then (if s.val < 128 then (if s.val < 127 then 4083103487611827900203939000221698 else 4934964930332607187155568088317958) else (if s.val < 129 then 5649919972828924845080932200218627 else 5698090774217841553849650250776582)) else (if s.val < 132 then (if s.val < 131 then 7790982316558064218787071719899140 else 6906162075497270762229790673993734) else (if s.val < 133 then 10809259094460770487587839081971717 else 8546502319706128322213004770803718)))) else (if s.val < 141 then (if s.val < 137 then (if s.val < 135 then 15291672685558472445089877140176902 else (if s.val < 136 then 13633585424824822316455685278138374 else 14731370952216848477098757971771398)) else (if s.val < 139 then (if s.val < 138 then 12245507561809735317719146358112262 else 10123459986755437471175233438220294) else (if s.val < 140 then 8446357875139965870236832401195014 else 4491287130792192033792068736253957))) else (if s.val < 145 then (if s.val < 143 then (if s.val < 142 then 12852712454402496220544776745779206 else 12818485842257130975832173005766662) else (if s.val < 144 then 13282446019969103431201472346324998 else 14160928040669796681386522402881542)) else (if s.val < 147 then (if s.val < 146 then 3155183052398744307243681461567489 else 9399631290925525447416399771205637) else (if s.val < 148 then 7678161409510996248728460748390405 else 6170924526683154007237138747228165))))) else (if s.val < 164 then (if s.val < 156 then (if s.val < 152 then (if s.val < 150 then 5050321160340818274594582702325765 else (if s.val < 151 then 2446566184323326110663563821449218 else 3794079092731344184711057548247042)) else (if s.val < 154 then (if s.val < 153 then 6719817318788923848498062650507268 else 5406531021317340587858127014068228) else (if s.val < 155 then 4411425093411827307166476539002884 else 2649390326299037795322497815543811))) else (if s.val < 160 then (if s.val < 158 then (if s.val < 157 then 2294448074819230103978823261356034 else 4938767832567281389663967415107587) else (if s.val < 159 then 4938767832567281389663967415107587 else 4031129815420334816118278802374659)) else (if s.val < 162 then (if s.val < 161 then 3062644527150018015573681252597764 else 2669672745574099481429091796647939) else (if s.val < 163 then 2446566184323326110663563821449218 else 6719817318788923848498062650507268)))) else (if s.val < 171 then (if s.val < 167 then (if s.val < 165 then 3794079092731344184711057548247042 else (if s.val < 166 then 3829573333716279823302955119935493 else 3366880748576061668173520233824260)) else (if s.val < 169 then (if s.val < 168 then 3101941705428493919324091854094339 else 2934611782677023144213719780687874) else (if s.val < 170 then 9399631290925525447416399771205637 else 22125578733662253417904161197916167))) else (if s.val < 175 then (if s.val < 173 then (if s.val < 172 then 22060928543379204855666687211470855 else 22168678863741419774472082504548359) else (if s.val < 174 then 22531227006733328269781605532303367 else 9399631290925525447416399771205637)) else (if s.val < 177 then (if s.val < 176 then 22531227006733328269781605532303367 else 2934611782677023144213719780687874) else (if s.val < 178 then 6719817318788923848498062650507268 else 3794079092731344184711057548247042)))))) else (if s.val < 209 then (if s.val < 194 then (if s.val < 186 then (if s.val < 182 then (if s.val < 180 then 22168678863741419774472082504548359 else (if s.val < 181 then 3101941705428493919324091854094339 else 2446566184323326110663563821449218)) else (if s.val < 184 then (if s.val < 183 then 4938767832567281389663967415107587 else 4031129815420334816118278802374659) else (if s.val < 185 then 4938767832567281389663967415107587 else 22060928543379204855666687211470855))) else (if s.val < 190 then (if s.val < 188 then (if s.val < 187 then 3366880748576061668173520233824260 else 2669672745574099481429091796647939) else (if s.val < 189 then 2294448074819230103978823261356034 else 3794079092731344184711057548247042)) else (if s.val < 192 then (if s.val < 191 then 4411425093411827307166476539002884 else 5406531021317340587858127014068228) else (if s.val < 193 then 6719817318788923848498062650507268 else 22125578733662253417904161197916167)))) else (if s.val < 201 then (if s.val < 197 then (if s.val < 195 then 4491287130792192033792068736253957 else (if s.val < 196 then 3829573333716279823302955119935493 else 3062644527150018015573681252597764)) else (if s.val < 199 then (if s.val < 198 then 2649390326299037795322497815543811 else 2446566184323326110663563821449218) else (if s.val < 200 then 3155183052398744307243681461567489 else 14160928040669796681386522402881542))) else (if s.val < 205 then (if s.val < 203 then (if s.val < 202 then 5050321160340818274594582702325765 else 13282446019969103431201472346324998) else (if s.val < 204 then 6170924526683154007237138747228165 else 12818485842257130975832173005766662)) else (if s.val < 207 then (if s.val < 206 then 7678161409510996248728460748390405 else 12852712454402496220544776745779206) else (if s.val < 208 then 9399631290925525447416399771205637 else 8446357875139965870236832401195014))))) else (if s.val < 224 then (if s.val < 216 then (if s.val < 212 then (if s.val < 210 then 10123459986755437471175233438220294 else (if s.val < 211 then 12245507561809735317719146358112262 else 14731370952216848477098757971771398)) else (if s.val < 214 then (if s.val < 213 then 13633585424824822316455685278138374 else 14552632148675880272541800245231622) else (if s.val < 215 then 14363752205615101244565320419508230 else 14761794629486495119894399938461702))) else (if s.val < 220 then (if s.val < 218 then (if s.val < 217 then 15839297926195984299751302726942726 else 17910639511091102436650565487296518) else (if s.val < 219 then 19478723571954986442549594103480327 else 19104766578396719090631286661840903)) else (if s.val < 222 then (if s.val < 221 then 19460976504655278321198069053390855 else 20729895068595603936810338902605831) else (if s.val < 223 then 20729895068595603936810338902605831 else 19460976504655278321198069053390855)))) else (if s.val < 231 then (if s.val < 227 then (if s.val < 225 then 19104766578396719090631286661840903 else (if s.val < 226 then 19478723571954986442549594103480327 else 17910639511091102436650565487296518)) else (if s.val < 229 then (if s.val < 228 then 15839297926195984299751302726942726 else 14761794629486495119894399938461702) else (if s.val < 230 then 14363752205615101244565320419508230 else 14552632148675880272541800245231622))) else (if s.val < 235 then (if s.val < 233 then (if s.val < 232 then 19913527833009852327237043063095303 else 19913527833009852327237043063095303) else (if s.val < 234 then 19809580538192816692795195364737030 else 19809580538192816692795195364737030)) else (if s.val < 237 then (if s.val < 236 then 22474182717633799750567962140999687 else 22474182717633799750567962140999687) else (if s.val < 238 then 20738768568395528130747456894795783 else 20738768568395528130747456894795783))))))))
private def w_6_1 (s : Fin 239) : ℕ := (wp_6 s >>> 0) &&& 1048575
private def w_6_2 (s : Fin 239) : ℕ := (wp_6 s >>> 20) &&& 1048575
private def w_6_3 (s : Fin 239) : ℕ := (wp_6 s >>> 40) &&& 1048575
private def w_6_4 (s : Fin 239) : ℕ := (wp_6 s >>> 60) &&& 1048575
private def w_6_5 (s : Fin 239) : ℕ := (wp_6 s >>> 80) &&& 1048575
private def w_6_6 (s : Fin 239) : ℕ := (wp_6 s >>> 100) &&& 1048575
private lemma init_6_ok : ∀ v : Fin 7, initO1 6 v.val = (init_6 v).map st_6 := by decide
private lemma step_6_ok_b : ∀ a : Fin 15, ∀ b : Fin 16, (if h : 16 * a.val + b.val < 239 then let s : Fin 239 := ⟨16 * a.val + b.val, h⟩; decide (∀ v : Fin 7, stepO1 6 (st_6 s) v.val = (nxt_6 s v).map st_6) else true) = true := by decide
private lemma step_6_ok : ∀ s : Fin 239, ∀ v : Fin 7, stepO1 6 (st_6 s) v.val = (nxt_6 s v).map st_6 := by
  intro s
  have h := step_6_ok_b ⟨s.val / 16, by omega⟩ ⟨s.val % 16, by omega⟩
  have hlt : 16 * (s.val / 16) + s.val % 16 < 239 := by omega
  rw [dif_pos hlt] at h
  have hse : (⟨16 * (s.val / 16) + s.val % 16, hlt⟩ : Fin 239) = s := by ext; dsimp; omega
  rw [hse] at h
  exact of_decide_eq_true h
private lemma w_6_1_ok_b : ∀ a : Fin 15, ∀ b : Fin 16, (if h : 16 * a.val + b.val < 239 then let s : Fin 239 := ⟨16 * a.val + b.val, h⟩; decide (w_6_1 s = ∑ v : Fin 7, if (nxt_6 s v).isSome then 1 else 0) else true) = true := by decide
private lemma w_6_1_ok : ∀ s : Fin 239, w_6_1 s = ∑ v : Fin 7, if (nxt_6 s v).isSome then 1 else 0 := by
  intro s
  have h := w_6_1_ok_b ⟨s.val / 16, by omega⟩ ⟨s.val % 16, by omega⟩
  have hlt : 16 * (s.val / 16) + s.val % 16 < 239 := by omega
  rw [dif_pos hlt] at h
  have hse : (⟨16 * (s.val / 16) + s.val % 16, hlt⟩ : Fin 239) = s := by ext; dsimp; omega
  rw [hse] at h
  exact of_decide_eq_true h
private lemma w_6_2_ok_b : ∀ a : Fin 15, ∀ b : Fin 16, (if h : 16 * a.val + b.val < 239 then let s : Fin 239 := ⟨16 * a.val + b.val, h⟩; decide (w_6_2 s = ∑ v : Fin 7, Option.elim (nxt_6 s v) 0 w_6_1) else true) = true := by decide
private lemma w_6_2_ok : ∀ s : Fin 239, w_6_2 s = ∑ v : Fin 7, Option.elim (nxt_6 s v) 0 w_6_1 := by
  intro s
  have h := w_6_2_ok_b ⟨s.val / 16, by omega⟩ ⟨s.val % 16, by omega⟩
  have hlt : 16 * (s.val / 16) + s.val % 16 < 239 := by omega
  rw [dif_pos hlt] at h
  have hse : (⟨16 * (s.val / 16) + s.val % 16, hlt⟩ : Fin 239) = s := by ext; dsimp; omega
  rw [hse] at h
  exact of_decide_eq_true h
private lemma w_6_3_ok_b : ∀ a : Fin 15, ∀ b : Fin 16, (if h : 16 * a.val + b.val < 239 then let s : Fin 239 := ⟨16 * a.val + b.val, h⟩; decide (w_6_3 s = ∑ v : Fin 7, Option.elim (nxt_6 s v) 0 w_6_2) else true) = true := by decide
private lemma w_6_3_ok : ∀ s : Fin 239, w_6_3 s = ∑ v : Fin 7, Option.elim (nxt_6 s v) 0 w_6_2 := by
  intro s
  have h := w_6_3_ok_b ⟨s.val / 16, by omega⟩ ⟨s.val % 16, by omega⟩
  have hlt : 16 * (s.val / 16) + s.val % 16 < 239 := by omega
  rw [dif_pos hlt] at h
  have hse : (⟨16 * (s.val / 16) + s.val % 16, hlt⟩ : Fin 239) = s := by ext; dsimp; omega
  rw [hse] at h
  exact of_decide_eq_true h
private lemma w_6_4_ok_b : ∀ a : Fin 15, ∀ b : Fin 16, (if h : 16 * a.val + b.val < 239 then let s : Fin 239 := ⟨16 * a.val + b.val, h⟩; decide (w_6_4 s = ∑ v : Fin 7, Option.elim (nxt_6 s v) 0 w_6_3) else true) = true := by decide
private lemma w_6_4_ok : ∀ s : Fin 239, w_6_4 s = ∑ v : Fin 7, Option.elim (nxt_6 s v) 0 w_6_3 := by
  intro s
  have h := w_6_4_ok_b ⟨s.val / 16, by omega⟩ ⟨s.val % 16, by omega⟩
  have hlt : 16 * (s.val / 16) + s.val % 16 < 239 := by omega
  rw [dif_pos hlt] at h
  have hse : (⟨16 * (s.val / 16) + s.val % 16, hlt⟩ : Fin 239) = s := by ext; dsimp; omega
  rw [hse] at h
  exact of_decide_eq_true h
private lemma w_6_5_ok_b : ∀ a : Fin 15, ∀ b : Fin 16, (if h : 16 * a.val + b.val < 239 then let s : Fin 239 := ⟨16 * a.val + b.val, h⟩; decide (w_6_5 s = ∑ v : Fin 7, Option.elim (nxt_6 s v) 0 w_6_4) else true) = true := by decide
private lemma w_6_5_ok : ∀ s : Fin 239, w_6_5 s = ∑ v : Fin 7, Option.elim (nxt_6 s v) 0 w_6_4 := by
  intro s
  have h := w_6_5_ok_b ⟨s.val / 16, by omega⟩ ⟨s.val % 16, by omega⟩
  have hlt : 16 * (s.val / 16) + s.val % 16 < 239 := by omega
  rw [dif_pos hlt] at h
  have hse : (⟨16 * (s.val / 16) + s.val % 16, hlt⟩ : Fin 239) = s := by ext; dsimp; omega
  rw [hse] at h
  exact of_decide_eq_true h
private lemma w_6_6_ok_b : ∀ a : Fin 15, ∀ b : Fin 16, (if h : 16 * a.val + b.val < 239 then let s : Fin 239 := ⟨16 * a.val + b.val, h⟩; decide (w_6_6 s = ∑ v : Fin 7, Option.elim (nxt_6 s v) 0 w_6_5) else true) = true := by decide
private lemma w_6_6_ok : ∀ s : Fin 239, w_6_6 s = ∑ v : Fin 7, Option.elim (nxt_6 s v) 0 w_6_5 := by
  intro s
  have h := w_6_6_ok_b ⟨s.val / 16, by omega⟩ ⟨s.val % 16, by omega⟩
  have hlt : 16 * (s.val / 16) + s.val % 16 < 239 := by omega
  rw [dif_pos hlt] at h
  have hse : (⟨16 * (s.val / 16) + s.val % 16, hlt⟩ : Fin 239) = s := by ext; dsimp; omega
  rw [hse] at h
  exact of_decide_eq_true h
private lemma a_6_val : a 6 = 111311 := by
  have htot : (∑ v : Fin 7, Option.elim (init_6 v) 0 w_6_6) = 111311 := by decide
  rw [← htot]
  exact a_eq_dfa_sum 6 239 st_6 init_6 nxt_6 w_6_1 w_6_2 w_6_3 w_6_4 w_6_5 w_6_6 init_6_ok step_6_ok w_6_1_ok w_6_2_ok w_6_3_ok w_6_4_ok w_6_5_ok w_6_6_ok
private def st_7 (s : Fin 322) : DState := unpackState (if s.val < 161 then (if s.val < 80 then (if s.val < 40 then (if s.val < 20 then (if s.val < 10 then (if s.val < 5 then (if s.val < 2 then (if s.val < 1 then 8323072 else 2164688552049) else (if s.val < 3 then 2130362237170 else (if s.val < 4 then 2061709607411 else 1924404347892))) else (if s.val < 7 then (if s.val < 6 then 1649793828853 else 1100572790774) else (if s.val < 8 then 8135 else (if s.val < 9 then 16777281 else 16777282)))) else (if s.val < 15 then (if s.val < 12 then (if s.val < 11 then 16777283 else 16777284) else (if s.val < 13 then 16777285 else (if s.val < 14 then 16777286 else 71))) else (if s.val < 17 then (if s.val < 16 then 58458338 else 58196195) else (if s.val < 18 then 57671908 else (if s.val < 19 then 56623333 else 54526182))))) else (if s.val < 30 then (if s.val < 25 then (if s.val < 22 then (if s.val < 21 then 199 else 8257536) else (if s.val < 23 then 2164671774801 else (if s.val < 24 then 125305315 else 124781028))) else (if s.val < 27 then (if s.val < 26 then 123732453 else 121635302) else (if s.val < 28 then 455 else (if s.val < 29 then 8126464 else 2130311905361)))) else (if s.val < 35 then (if s.val < 32 then (if s.val < 31 then 2130311905490 else 258999268) else (if s.val < 33 then 257950693 else (if s.val < 34 then 255853542 else 967))) else (if s.val < 37 then (if s.val < 36 then 7864320 else 2061592166481) else (if s.val < 38 then 2061592166610 else (if s.val < 39 then 2061592166867 else 526387173)))))) else (if s.val < 60 then (if s.val < 50 then (if s.val < 45 then (if s.val < 42 then (if s.val < 41 then 524290022 else 1991) else (if s.val < 43 then 7340032 else (if s.val < 44 then 1924152688721 else 1924152688850))) else (if s.val < 47 then (if s.val < 46 then 1924152689107 else 1924152689620) else (if s.val < 48 then 1061162982 else (if s.val < 49 then 4039 else 6291456)))) else (if s.val < 55 then (if s.val < 52 then (if s.val < 51 then 1649273733201 else 1649273733330) else (if s.val < 53 then 1649273733587 else (if s.val < 54 then 1649273734100 else 1649273735125))) else (if s.val < 57 then (if s.val < 56 then 4194304 else 1099515822081) else (if s.val < 58 then 1099515822082 else (if s.val < 59 then 1099515822083 else 1099515822084))))) else (if s.val < 70 then (if s.val < 65 then (if s.val < 62 then (if s.val < 61 then 1099515822085 else 1099515822086) else (if s.val < 63 then 8257569 else (if s.val < 64 then 8126498 else 7864355))) else (if s.val < 67 then (if s.val < 66 then 7340068 else 6291493) else (if s.val < 68 then 4194342 else (if s.val < 69 then 8257537 else 8126465)))) else (if s.val < 75 then (if s.val < 72 then (if s.val < 71 then 8126466 else 7864321) else (if s.val < 73 then 7864322 else (if s.val < 74 then 7864323 else 7340033))) else (if s.val < 77 then (if s.val < 76 then 7340034 else 7340035) else (if s.val < 78 then 7340036 else (if s.val < 79 then 6291457 else 6291458))))))) else (if s.val < 120 then (if s.val < 100 then (if s.val < 90 then (if s.val < 85 then (if s.val < 82 then (if s.val < 81 then 6291459 else 6291460) else (if s.val < 83 then 6291461 else (if s.val < 84 then 4194305 else 4194306))) else (if s.val < 87 then (if s.val < 86 then 4194307 else 4194308) else (if s.val < 88 then 4194309 else (if s.val < 89 then 4194310 else 2164671774721)))) else (if s.val < 95 then (if s.val < 92 then (if s.val < 91 then 2130311905330 else 74973475) else (if s.val < 93 then 74449188 else (if s.val < 94 then 73400613 else 71303462))) else (if s.val < 97 then (if s.val < 96 then 263 else 2130311905281) else (if s.val < 98 then 2061592166451 else (if s.val < 99 then 141558308 else 140509733))))) else (if s.val < 110 then (if s.val < 105 then (if s.val < 102 then (if s.val < 101 then 138412582 else 519) else (if s.val < 103 then 2061592166401 else (if s.val < 104 then 1924152688692 else 274727973))) else (if s.val < 107 then (if s.val < 106 then 272630822 else 1031) else (if s.val < 108 then 1924152688641 else (if s.val < 109 then 1649273733173 else 541067302)))) else (if s.val < 115 then (if s.val < 112 then (if s.val < 111 then 2055 else 1649273733121) else (if s.val < 113 then 1099515822134 else (if s.val < 114 then 4103 else 65))) else (if s.val < 117 then (if s.val < 116 then 65536 else 16777329) else (if s.val < 118 then 50331842 else (if s.val < 119 then 50331843 else 50331844)))))) else (if s.val < 140 then (if s.val < 130 then (if s.val < 125 then (if s.val < 122 then (if s.val < 121 then 50331845 else 50331846) else (if s.val < 123 then 2130311905282 else (if s.val < 124 then 2061592166402 else 1924152688642))) else (if s.val < 127 then (if s.val < 126 then 1649273733122 else 66) else (if s.val < 128 then 194 else (if s.val < 129 then 131072 else 34359869521)))) else (if s.val < 135 then (if s.val < 132 then (if s.val < 131 then 50331890 else 117440963) else (if s.val < 133 then 117440964 else (if s.val < 134 then 117440965 else 117440966))) else (if s.val < 137 then (if s.val < 136 then 2061592166403 else 1924152688643) else (if s.val < 138 then 1649273733123 else (if s.val < 139 then 67 else 195))))) else (if s.val < 150 then (if s.val < 145 then (if s.val < 142 then (if s.val < 141 then 451 else 262144) else (if s.val < 143 then 68719738961 else (if s.val < 144 then 68719739090 else 117441011))) else (if s.val < 147 then (if s.val < 146 then 251659204 else 251659205) else (if s.val < 148 then 251659206 else (if s.val < 149 then 1924152688644 else 1649273733124)))) else (if s.val < 155 then (if s.val < 152 then (if s.val < 151 then 68 else 196) else (if s.val < 153 then 452 else (if s.val < 154 then 964 else 524288))) else (if s.val < 158 then (if s.val < 156 then 137439477841 else (if s.val < 157 then 137439477970 else 137439478227)) else (if s.val < 159 then 251659252 else (if s.val < 160 then 520095685 else 520095686)))))))) else (if s.val < 241 then (if s.val < 201 then (if s.val < 181 then (if s.val < 171 then (if s.val < 166 then (if s.val < 163 then (if s.val < 162 then 1649273733125 else 69) else (if s.val < 164 then 197 else (if s.val < 165 then 453 else 965))) else (if s.val < 168 then (if s.val < 167 then 1989 else 1048576) else (if s.val < 169 then 274878955601 else (if s.val < 170 then 274878955730 else 274878955987)))) else (if s.val < 176 then (if s.val < 173 then (if s.val < 172 then 274878956500 else 520095733) else (if s.val < 174 then 1056968646 else (if s.val < 175 then 70 else 81))) else (if s.val < 178 then (if s.val < 177 then 198 else 210) else (if s.val < 179 then 454 else (if s.val < 180 then 467 else 966))))) else (if s.val < 191 then (if s.val < 186 then (if s.val < 183 then (if s.val < 182 then 980 else 1990) else (if s.val < 184 then 2005 else (if s.val < 185 then 4038 else 4054))) else (if s.val < 188 then (if s.val < 187 then 2164671774737 else 41681058) else (if s.val < 189 then 41418915 else (if s.val < 190 then 40894628 else 39846053)))) else (if s.val < 196 then (if s.val < 193 then (if s.val < 192 then 37748902 else 135) else (if s.val < 194 then 2130311905298 else (if s.val < 195 then 2061592166419 else 1924152688660))) else (if s.val < 198 then (if s.val < 197 then 1649273733141 else 1099515822102) else (if s.val < 199 then 17 else (if s.val < 200 then 33554562 else 33554563)))))) else (if s.val < 221 then (if s.val < 211 then (if s.val < 206 then (if s.val < 203 then (if s.val < 202 then 33554564 else 33554565) else (if s.val < 204 then 33554566 else (if s.val < 205 then 130 else 18))) else (if s.val < 208 then (if s.val < 207 then 67109123 else 67109124) else (if s.val < 209 then 67109125 else (if s.val < 210 then 67109126 else 131)))) else (if s.val < 216 then (if s.val < 213 then (if s.val < 212 then 259 else 19) else (if s.val < 214 then 134218244 else (if s.val < 215 then 134218245 else 134218246))) else (if s.val < 218 then (if s.val < 217 then 132 else 260) else (if s.val < 219 then 516 else (if s.val < 220 then 20 else 268436485))))) else (if s.val < 231 then (if s.val < 226 then (if s.val < 223 then (if s.val < 222 then 268436486 else 133) else (if s.val < 224 then 261 else (if s.val < 225 then 517 else 1029))) else (if s.val < 228 then (if s.val < 227 then 21 else 536872966) else (if s.val < 229 then 134 else (if s.val < 230 then 262 else 518)))) else (if s.val < 236 then (if s.val < 233 then (if s.val < 232 then 1030 else 2054) else (if s.val < 234 then 22 else (if s.val < 235 then 2130362237138 else 2061709607379))) else (if s.val < 238 then (if s.val < 237 then 1924404347860 else 1649793828821) else (if s.val < 239 then 1100572790742 else (if s.val < 240 then 33 else 2164688552033))))))) else (if s.val < 281 then (if s.val < 261 then (if s.val < 251 then (if s.val < 246 then (if s.val < 243 then (if s.val < 242 then 131073 else 34) else (if s.val < 244 then 34359869441 else (if s.val < 245 then 2130362237154 else 262145))) else (if s.val < 248 then (if s.val < 247 then 262146 else 35) else (if s.val < 249 then 68719738881 else (if s.val < 250 then 68719738882 else 2061709607395)))) else (if s.val < 256 then (if s.val < 253 then (if s.val < 252 then 524289 else 524290) else (if s.val < 254 then 524291 else (if s.val < 255 then 36 else 137439477761))) else (if s.val < 258 then (if s.val < 257 then 137439477762 else 137439477763) else (if s.val < 259 then 1924404347876 else (if s.val < 260 then 1048577 else 1048578))))) else (if s.val < 271 then (if s.val < 266 then (if s.val < 263 then (if s.val < 262 then 1048579 else 1048580) else (if s.val < 264 then 37 else (if s.val < 265 then 274878955521 else 274878955522))) else (if s.val < 268 then (if s.val < 267 then 274878955523 else 274878955524) else (if s.val < 269 then 1649793828837 else (if s.val < 270 then 2097152 else 2097153)))) else (if s.val < 276 then (if s.val < 273 then (if s.val < 272 then 2097154 else 2097155) else (if s.val < 274 then 2097156 else (if s.val < 275 then 2097157 else 38))) else (if s.val < 278 then (if s.val < 277 then 16777313 else 549757911041) else (if s.val < 279 then 50331874 else (if s.val < 280 then 549757911042 else 117440995)))))) else (if s.val < 301 then (if s.val < 291 then (if s.val < 286 then (if s.val < 283 then (if s.val < 282 then 549757911043 else 251659236) else (if s.val < 284 then 549757911044 else (if s.val < 285 then 520095717 else 549757911045))) else (if s.val < 288 then (if s.val < 287 then 549757911121 else 549757911250) else (if s.val < 289 then 549757911507 else (if s.val < 290 then 549757912020 else 549757913045)))) else (if s.val < 296 then (if s.val < 293 then (if s.val < 292 then 1056968678 else 16777297) else (if s.val < 294 then 50331858 else (if s.val < 295 then 117440979 else 251659220))) else (if s.val < 298 then (if s.val < 297 then 520095701 else 1056968662) else (if s.val < 299 then 58458354 else (if s.val < 300 then 125305331 else 258999284))))) else (if s.val < 311 then (if s.val < 306 then (if s.val < 303 then (if s.val < 302 then 526387189 else 1061162998) else (if s.val < 304 then 2164671774833 else (if s.val < 305 then 2130311905522 else 2061592166899))) else (if s.val < 308 then (if s.val < 307 then 1924152689652 else 1649273735157) else (if s.val < 309 then 2164671774753 else (if s.val < 310 then 2130311905314 else 2061592166435)))) else (if s.val < 316 then (if s.val < 313 then (if s.val < 312 then 1924152688676 else 1649273733157) else (if s.val < 314 then 1099515822118 else (if s.val < 315 then 25034849 else 1099515826134))) else (if s.val < 319 then (if s.val < 317 then 2164671774769 else (if s.val < 318 then 1056968694 else 2164688552017)) else (if s.val < 320 then 1100572790758 else (if s.val < 321 then 25034865 else 1099515826166)))))))))
private def init_7 (v : Fin 8) : Option (Fin 322) := (if v.val < 4 then (if v.val < 2 then (if v.val < 1 then some ⟨0, by decide⟩ else some ⟨1, by decide⟩) else (if v.val < 3 then some ⟨2, by decide⟩ else some ⟨3, by decide⟩)) else (if v.val < 6 then (if v.val < 5 then some ⟨4, by decide⟩ else some ⟨5, by decide⟩) else (if v.val < 7 then some ⟨6, by decide⟩ else some ⟨7, by decide⟩)))
private def nxt_7 (s : Fin 322) (v : Fin 8) : Option (Fin 322) := unpackNxt 322 (if s.val < 161 then (if s.val < 80 then (if s.val < 40 then (if s.val < 20 then (if s.val < 10 then (if s.val < 5 then (if s.val < 2 then (if s.val < 1 then 17725029861730415551488 else 24815503877065484011521) else (if s.val < 3 then 33087723561623042939926 else (if s.val < 4 then 41359943246151653816349 else 49632162893355903128612))) else (if s.val < 7 then (if s.val < 6 then 57904336454500209438763 else 9452865400197005495346) else (if s.val < 8 then 71549879214051222584 else (if s.val < 9 then 78474170244651875329 else 78474170244651881494)))) else (if s.val < 15 then (if s.val < 12 then (if s.val < 11 then 78474170244659222557 else 78474170254324998180) else (if s.val < 13 then 78474183451688905771 else (if s.val < 14 then 78492202252544064562 else 102709188851754160184))) else (if s.val < 17 then (if s.val < 16 then 113446429068753839941654 else 120536903084088881153053) else (if s.val < 18 then 126445631430170296556580 else (if s.val < 19 then 131172614074073918582827 else 134717818431744740802610))))) else (if s.val < 30 then (if s.val < 25 then (if s.val < 22 then (if s.val < 21 then 102709188851754132536 else 17725029861730415660032) else (if s.val < 23 then 24933216824585695122548 else (if s.val < 24 then 120536903084088935679005 else 126445631430170350033956))) else (if s.val < 27 then (if s.val < 26 then 131172614074073969963051 else 134717818431744789037106) else (if s.val < 28 then 102709188851725820984 else (if s.val < 29 then 17725029861730538343424 else 24933216824585705608308)))) else (if s.val < 35 then (if s.val < 32 then (if s.val < 31 then 33212360800173875660929 else 126445631430236922027044) else (if s.val < 33 then 131172614074138394472491 else (if s.val < 34 then 134717818431805992321074 else 102709188822734791736))) else (if s.val < 37 then (if s.val < 36 then 17725029861867977296896 else 24933216824608254186612) else (if s.val < 38 then 33212360800183539337345 else (if s.val < 39 then 41491504775762056199310 else 131172614152203720044587)))))) else (if s.val < 60 then (if s.val < 50 then (if s.val < 45 then (if s.val < 42 then (if s.val < 41 then 134717818506572783009842 else 102709159135920841784) else (if s.val < 43 then 17725030014700093557760 else (if s.val < 44 then 24933216859792626275444 else 33212360822173771892865))) else (if s.val < 47 then (if s.val < 46 then 41491504784558149221518 else 49770648751350236737691) else (if s.val < 48 then 134717907452665423577138 else (if s.val < 49 then 102678759838436090936 else 17725198899686119951360)))) else (if s.val < 55 then (if s.val < 52 then (if s.val < 51 then 24933265273488620508276 else 33212395725070884014209) else (if s.val < 53 then 41491526176656379231374 else (if s.val < 54 then 49770656632649584636059 else 58049792726938417276072))) else (if s.val < 57 then (if s.val < 56 then 17910819261927822314496 else 24996675956241997152256) else (if s.val < 58 then 33263124271273634611200 else (if s.val < 59 then 41529572586346021830656 else 49796020931063347068928))))) else (if s.val < 70 then (if s.val < 65 then (if s.val < 62 then (if s.val < 61 then 58062487259392856211456 else 9659383731483599618048) else (if s.val < 63 then 228075758983337446927360 else (if s.val < 64 then 113446429068753947852800 else 120536903084192959561728))) else (if s.val < 67 then (if s.val < 66 then 126445631531245832765440 else 131172713067421055844352) else (if s.val < 68 then 134815723219697044291584 else (if s.val < 69 then 228089607565398648232960 else 228089607565398653475840)))) else (if s.val < 75 then (if s.val < 72 then (if s.val < 71 then 113579144646840352243712 else 228089607565409390894080) else (if s.val < 73 then 113579144646845720952832 else (if s.val < 74 then 120669618662175198412800 else 228089607581902065310720))) else (if s.val < 77 then (if s.val < 76 then 113579144657840837230592 else 120669618667672756551680) else (if s.val < 78 then 126579501056557699825664 else (if s.val < 79 then 228089630099900202163200 else 113579161546339439869952))))))) else (if s.val < 120 then (if s.val < 100 then (if s.val < 90 then (if s.val < 85 then (if s.val < 82 then (if s.val < 81 then 120669629926671824977920 else 126579506686057234038784) else (if s.val < 83 then 131308791581961869066240 else (if s.val < 84 then 228118453137515373337600 else 113602219976431576809472))) else (if s.val < 87 then (if s.val < 86 then 120686923749240927682560 else 126591035901103302508544) else (if s.val < 88 then 131314556189484903301120 else (if s.val < 89 then 134857228393862890782720 else 24933216824585695182848)))) else (if s.val < 95 then (if s.val < 92 then (if s.val < 91 then 33087723561623286366208 else 120536903084088935579648) else (if s.val < 93 then 126445631430170349928448 else (if s.val < 94 then 131172614074073969852416 else 134717818431744788922368))) else (if s.val < 97 then (if s.val < 96 then 102709188851725762560 else 24933216824585705668608) else (if s.val < 98 then 41359943246400916209664 else (if s.val < 99 then 126445631430236791898112 else 131172614074138263289856))))) else (if s.val < 110 then (if s.val < 105 then (if s.val < 102 then (if s.val < 101 then 134717818431805860085760 else 102709188822673915904) else (if s.val < 103 then 24933216824608254246912 else (if s.val < 104 then 49632163148594145312768 else 131172614152056486232064))) else (if s.val < 107 then (if s.val < 106 then 134717818506424474402816 else 102709159072509198336) else (if s.val < 108 then 24933216859792626335744 else (if s.val < 109 then 57904597811856687677440 else 134717907287590370803712)))) else (if s.val < 115 then (if s.val < 112 then (if s.val < 111 then 102678693804326780928 else 24933265273488620568576) else (if s.val < 113 then 9720488571227762507776 else (if s.val < 114 then 71481133285624512512 else 245876))) else (if s.val < 117 then (if s.val < 116 then 9216 else 78474170244652057601) else (if s.val < 118 then 78474170244651902998 else (if s.val < 119 then 78474170244659250205 else 78474170254325029924)))))) else (if s.val < 140 then (if s.val < 130 then (if s.val < 125 then (if s.val < 122 then (if s.val < 121 then 78474183451688939563 else 78492202252544098354) else (if s.val < 123 then 33212360800173924990976 else (if s.val < 124 then 33212360800183588667392 else 33212360822173821222912))) else (if s.val < 127 then (if s.val < 126 then 33212395725070933344256 else 255051905) else (if s.val < 128 then 255053953 else (if s.val < 129 then 10603520 else 123851892)))) else (if s.val < 135 then (if s.val < 132 then (if s.val < 131 then 78474170244841626646 else 78474170244713776157) else (if s.val < 133 then 78474170254378507300 else (if s.val < 134 then 78474183451740319787 else 78492202252592332850))) else (if s.val < 137 then (if s.val < 136 then 41491504775799672848384 else 41491504784595765870592) else (if s.val < 138 then 41491526176693995880448 else (if s.val < 139 then 266547222670 else 266547225742))))) else (if s.val < 150 then (if s.val < 145 then (if s.val < 142 then (if s.val < 141 then 266550371470 else 11944446976) else (if s.val < 143 then 127909614708 else (if s.val < 144 then 141871417473 else 78474170444333217821))) else (if s.val < 147 then (if s.val < 146 then 78474170320950500388 else 78474183516164829227) else (if s.val < 148 then 78492202313795616818 else (if s.val < 149 then 49770648776662648537088 else 49770656657961996435456)))) else (if s.val < 155 then (if s.val < 152 then (if s.val < 151 then 280648461054107 else 280648461058203) else (if s.val < 153 then 280648465252507 else (if s.val < 154 then 280652760219803 else 13343522933760))) else (if s.val < 158 then (if s.val < 156 then 132091853526132 else (if s.val < 157 then 146386581588097 else 160684541361294)) else (if s.val < 159 then 78474382422451459108 else (if s.val < 160 then 78474261581490401323 else 78492277080586305586)))))))) else (if s.val < 241 then (if s.val < 201 then (if s.val < 181 then (if s.val < 171 then (if s.val < 166 then (if s.val < 163 then (if s.val < 162 then 58049805122842180894720 else 297527028558860456) else (if s.val < 164 then 297527028558865576 else (if s.val < 165 then 297527028564108456 else 297527033932817576))) else (if s.val < 168 then (if s.val < 167 then 297532531490956456 else 14802874428148736) else (if s.val < 169 then 136401164953572468 else (if s.val < 170 then 151038964331055233 else 165676766940249230)))) else (if s.val < 176 then (if s.val < 173 then (if s.val < 172 then 180318977259630747 else 78701581114692120619) else (if s.val < 174 then 78581223173226872882 else (if s.val < 175 then 318516259305474505998 else 283764))) else (if s.val < 178 then (if s.val < 177 then 318516259305474513166 else 292685953) else (if s.val < 179 then 318516259305482901774 else (if s.val < 180 then 301872594062 else 318516259315146578190))))) else (if s.val < 191 then (if s.val < 186 then (if s.val < 183 then (if s.val < 182 then 311331606655131 else 318516270310262855950) else (if s.val < 184 then 321070773238408360 else (if s.val < 185 then 318528655209238124814 else 336981035387076246798))) else (if s.val < 188 then (if s.val < 187 then 24933216824585695302656 else 113446429068753839941632) else (if s.val < 189 then 120536903084088881153024 else (if s.val < 190 then 126445631430170296556544 else 131172614074073918582784)))) else (if s.val < 196 then (if s.val < 193 then (if s.val < 192 then 134717818431744740802560 else 102709188851754132480) else (if s.val < 194 then 33212360800174046625792 else (if s.val < 195 then 41491504775923153158144 else 49770648902006974103552))) else (if s.val < 198 then (if s.val < 197 then 58049932349531654111232 else 9788510939999566479360) else (if s.val < 199 then 9216 else (if s.val < 200 then 78474170244651902976 else 78474170244659250176)))))) else (if s.val < 221 then (if s.val < 211 then (if s.val < 206 then (if s.val < 203 then (if s.val < 202 then 78474170254325029888 else 78474183451688939520) else (if s.val < 204 then 78492202252544098304 else (if s.val < 205 then 255053824 else 123912192))) else (if s.val < 208 then (if s.val < 207 then 78474170244713676800 else 78474170254378401792) else (if s.val < 209 then 78474183451740209152 else (if s.val < 210 then 78492202252592218112 else 266547225600)))) else (if s.val < 216 then (if s.val < 213 then (if s.val < 212 then 266550116352 else 141920747520) else (if s.val < 214 then 78474170320820371456 else (if s.val < 215 then 78474183516033646592 else 78492202313663381504))) else (if s.val < 218 then (if s.val < 217 then 280648461058048 else 280648464990208) else (if s.val < 219 then 280652490473472 else (if s.val < 220 then 160722158010368 else 78474261434256588800))))) else (if s.val < 231 then (if s.val < 226 then (if s.val < 223 then (if s.val < 222 then 78492276932277698560 else 297527028558865408) else (if s.val < 224 then 297527028563836928 else (if s.val < 225 then 297527033653624832 else 297532244522696704))) else (if s.val < 228 then (if s.val < 227 then 180344289671430144 else 78581058098174099456) else (if s.val < 229 then 318516259305474512896 else (if s.val < 230 then 318516259305482616832 else 318516259314852691968)))) else (if s.val < 236 then (if s.val < 233 then (if s.val < 232 then 318516270007173775360 else 318528342644846755840) else (if s.val < 234 then 200815707689027026944 else (if s.val < 235 then 33087723561623353318422 else 41359943246469481396253))) else (if s.val < 238 then (if s.val < 237 then 49632163218811344950308 else 57904669720872634855467) else (if s.val < 239 then 9794130165560632200242 else (if s.val < 240 then 78474170244651902976 else 24815503877065484320769))))))) else (if s.val < 281 then (if s.val < 261 then (if s.val < 251 then (if s.val < 246 then (if s.val < 243 then (if s.val < 242 then 209918976 else 78474170244713676800) else (if s.val < 244 then 123912192 else (if s.val < 245 then 33087723561623359609878 else 216037268480))) else (if s.val < 248 then (if s.val < 247 then 222480564224 else 78474170320820371456) else (if s.val < 249 then 127909675008 else (if s.val < 250 then 141920747520 else 41359943246475923847197)))) else (if s.val < 256 then (if s.val < 253 then (if s.val < 252 then 222328123497472 else 228926267850752) else (if s.val < 254 then 235524195352576 else (if s.val < 255 then 78474261434256588800 else 132091853586432))) else (if s.val < 258 then (if s.val < 257 then 146386630918144 else 160722158010368) else (if s.val < 259 then 49632163225408414716964 else (if s.val < 260 then 228796501886966784 else 235553001914236928))))) else (if s.val < 271 then (if s.val < 266 then (if s.val < 263 then (if s.val < 262 then 242309501724655616 else 249065771970330624) else (if s.val < 264 then 78581058098174099456 else (if s.val < 265 then 136401164953632768 else 151038964380385280))) else (if s.val < 268 then (if s.val < 267 then 165676804556898304 else 180344289671430144) else (if s.val < 269 then 57904676476272075911211 else (if s.val < 270 then 16324588924950400000 else 235447301439820602368)))) else (if s.val < 276 then (if s.val < 273 then (if s.val < 272 then 242365957467954741248 else 249284613495872028672) else (if s.val < 274 then 256203269294224572416 else (if s.val < 275 then 263121682329214386176 else 71481133285624512512))) else (if s.val < 278 then (if s.val < 277 then 78474170244652127233 else 140841238422983196672) else (if s.val < 279 then 78474170244909852694 else (if s.val < 280 then 155830344983416848384 else 78474170508854264861)))))) else (if s.val < 301 then (if s.val < 291 then (if s.val < 286 then (if s.val < 283 then (if s.val < 282 then 170819451584600260608 else 78474440800810933284) else (if s.val < 284 then 185808587830721691648 else (if s.val < 285 then 78751232958573686827 else 200815707689027026944))) else (if s.val < 288 then (if s.val < 287 then 140841238422983136372 else 155830344983367518337) else (if s.val < 289 then 170819451546983611534 else (if s.val < 290 then 185808562518309892251 else 200803311785263408296)))) else (if s.val < 296 then (if s.val < 293 then (if s.val < 292 then 362199913306511228978 else 78474170244652133377) else (if s.val < 294 then 78474170244601502742 else (if s.val < 295 then 78474170200593823773 else 78474132833311953956))) else (if s.val < 298 then (if s.val < 297 then 78443750036025159723 else 55402216146595793970) else (if s.val < 299 then 113446429068753747598358 else (if s.val < 300 then 120536903083987907409949 else 126445631321281027675172))))) else (if s.val < 311 then (if s.val < 306 then (if s.val < 303 then (if s.val < 302 then 131172498072265334763563 else 134595577196242603658290) else (if s.val < 304 then 24815503877065484011636 else (if s.val < 305 then 33087723561623043049601 else 41359943246151772421262))) else (if s.val < 308 then (if s.val < 307 then 49632162893483803308187 else 57904336592073511838888) else (if s.val < 309 then 24815503877065484033024 else (if s.val < 310 then 33087723561623072456704 else 41359943246189389070336)))) else (if s.val < 316 then (if s.val < 313 then (if s.val < 312 then 49632162939686936035328 else 57904391772173735477248) else (if s.val < 314 then 9809263527082489724928 else (if s.val < 315 then 228075758983337447060481 else 9811689960246144695566))) else (if s.val < 319 then (if s.val < 317 then 24815503877065484336128 else (if s.val < 318 then 368996865399658171442 else 24815503877065484338177)) else (if s.val < 320 then 9816035674148162292786 else (if s.val < 321 then 228075758983337446737921 else 9453131372313415286030))))))))) v.val
private def wp_7 (s : Fin 322) : ℕ := (if s.val < 161 then (if s.val < 80 then (if s.val < 40 then (if s.val < 20 then (if s.val < 10 then (if s.val < 5 then (if s.val < 2 then (if s.val < 1 then 27392667659444760725244823395631111 else 48608072411059016782997760319160328) else (if s.val < 3 then 48525675151058410766023611658534920 else (if s.val < 4 then 48586522423390704506794140556591112 else 48586522423390704506794140556591112))) else (if s.val < 7 then (if s.val < 6 then 48525675151058410766023611658534920 else 48608072411059016782997760319160328) else (if s.val < 8 then 27392667659444760725244823395631111 else (if s.val < 9 then 28643838691857676714139347593461767 else 24568341228739850880371101177741319)))) else (if s.val < 15 then (if s.val < 12 then (if s.val < 11 then 20600594090819946702629081551208455 else 17000465695875012298571114392584199) else (if s.val < 13 then 14016415609906820333006947182706695 else (if s.val < 14 then 11891832797725157525676474371145735 else 10870106222930885929626465839611911))) else (if s.val < 17 then (if s.val < 16 then 37048364023445585289072813258309640 else 31257734896855498423433974870179848) else (if s.val < 18 then 26277134688776943204494260107739144 else (if s.val < 19 then 22124310496732776702735437209272328 else 18960253975966203722898687674810376))))) else (if s.val < 30 then (if s.val < 25 then (if s.val < 22 then (if s.val < 21 then 11500128723569001495423428918771719 else 22531226621085844238732622307524615) else (if s.val < 23 then 30613768436669853565477485954465800 else (if s.val < 24 then 33592747807806982966562064008478728 else 28267346568766494228623975335854088))) else (if s.val < 27 then (if s.val < 26 then 23855921603500877587616372004749320 else 20519464567253337848280435515195400) else (if s.val < 28 then 12973139057115652241055583281610759 else (if s.val < 29 then 18486152714345027746050585602818055 else 26340517379575546329406498523840520)))) else (if s.val < 35 then (if s.val < 32 then (if s.val < 31 then 30293052726008752021004556388270088 else 31375626506644366150139864823103496) else (if s.val < 33 then 26572497429745889612054600733425672 else (if s.val < 34 then 22974904319076443274666890404823048 else 15298010771727804368416151251714055))) else (if s.val < 37 then (if s.val < 36 then 15298010771727804368416151251714055 else 22974904319076443274666890404823048) else (if s.val < 38 then 26572497429745889612054600733425672 else (if s.val < 39 then 31375626506644366150139864823103496 else 30293052726008752021004556388270088)))))) else (if s.val < 60 then (if s.val < 50 then (if s.val < 45 then (if s.val < 42 then (if s.val < 41 then 26340517379575546329406498523840520 else 18486152714345027746050585602818055) else (if s.val < 43 then 12973139057115652241055583281610759 else (if s.val < 44 then 20519464567253337848280435515195400 else 23855921603500877587616372004749320))) else (if s.val < 47 then (if s.val < 46 then 28267346568766494228623975335854088 else 33592747807806982966562064008478728) else (if s.val < 48 then 30613768436669853565477485954465800 else (if s.val < 49 then 22531226621085844238732622307524615 else 11500128723569001495423428918771719)))) else (if s.val < 55 then (if s.val < 52 then (if s.val < 51 then 18960253975966203722898687674810376 else 22124310496732776702735437209272328) else (if s.val < 53 then 26277134688776943204494260107739144 else (if s.val < 54 then 31257734896855498423433974870179848 else 37048364023445585289072813258309640))) else (if s.val < 57 then (if s.val < 56 then 10870106222930885929626465839611911 else 11891832797725157525676474371145735) else (if s.val < 58 then 14016415609906820333006947182706695 else (if s.val < 59 then 17000465695875012298571114392584199 else 20600594090819946702629081551208455))))) else (if s.val < 70 then (if s.val < 65 then (if s.val < 62 then (if s.val < 61 then 24568341228739850880371101177741319 else 28643838691857676714139347593461767) else (if s.val < 63 then 33398797217615035695246014486151175 else (if s.val < 64 then 24317346363955453796326438372114438 else 18046277525688045517122994125668357))) else (if s.val < 67 then (if s.val < 66 then 13527102215881664130276186216464388 else 10139939142326798516969715856834563) else (if s.val < 68 then 7560269671575895950341915918991362 else (if s.val < 69 then 19016030607211944483338140395765767 else 15630135175794827515059963706736647)))) else (if s.val < 75 then (if s.val < 72 then (if s.val < 71 then 13040324360006638321378751587287046 else 12943983001431999168918683304067079) else (if s.val < 73 then 10714185052822715752867359054888966 else (if s.val < 74 then 9357798569661333469429188705386501 else 10980391805807904562360020356825095))) else (if s.val < 77 then (if s.val < 76 then 9007927001580518185516144978296838 else 7827744002625758047761795529048069) else (if s.val < 78 then 7150818416480994378674159095906308 else (if s.val < 79 then 9741896898585484350254985826533383 else 7935494371345040338809590647881734))))))) else (if s.val < 120 then (if s.val < 100 then (if s.val < 90 then (if s.val < 85 then (if s.val < 82 then (if s.val < 81 then 6868132309660524790372300553715717 else 6263462829489441867764528012328964) else (if s.val < 83 then 5957958970761348236911092654145539 else (if s.val < 84 then 9228498285809369936520834312044551 else 7504493071762282993073930881728518))) else (if s.val < 87 then (if s.val < 86 then 6492907653412775624594422113501189 else 5923732400928418960525833166389252) else (if s.val < 88 then 5638510957848608404013599658344451 else (if s.val < 89 then 5578931384473583747676968162689026 else 24218469887937164623927032468733959)))) else (if s.val < 95 then (if s.val < 92 then (if s.val < 91 then 37791207553232328487479138822651911 else 24891592170483636406077642823958534) else (if s.val < 93 then 21034130621485388029595054862499846 else (if s.val < 94 then 17726829555087728970405299586334726 else 15112933510877111598097820388687878))) else (if s.val < 97 then (if s.val < 96 then 7894929575107325264795541739405317 else 19945218830842857387856045038108679) else (if s.val < 98 then 35032799237836948720517464348164103 else (if s.val < 99 then 19866624156338213260366379341578245 else 16786232593320598785696183062888453))))) else (if s.val < 110 then (if s.val < 105 then (if s.val < 102 then (if s.val < 101 then 14316848747759153125976689157865477 else 7154621450488671694172575624069124) else (if s.val < 103 then 16579605770343754333116436919091207 else (if s.val < 104 then 33307526356264674378913862054313991 else 16168886611982940306296474008813572))) else (if s.val < 107 then (if s.val < 106 then 13803450136191954155557028282499076 else 6676717062981421523447111307231235) else (if s.val < 108 then 14124166018520648906729982029463559 else (if s.val < 109 then 32276926132972563576982996266254343 else 13438366681119242989848196920901635)))) else (if s.val < 115 then (if s.val < 112 then (if s.val < 111 then 6331916021139141792849123934732290 else 12564955427233514781348234189078535) else (if s.val < 113 then 31837051213906197072419916992217095 else (if s.val < 114 then 6007397396154070956208067099754497 else 5578931384473583747676968162689026))) else (if s.val < 117 then (if s.val < 116 then 6007397396154070956208067099754497 else 31837051213906197072419916992217095) else (if s.val < 118 then 25844865662431591794290015338496007 else (if s.val < 119 then 21661617880160479167174012018098183 else 17889088969734578003616857904381959)))))) else (if s.val < 140 then (if s.val < 130 then (if s.val < 125 then (if s.val < 122 then (if s.val < 121 then 14775738497155660968428300478185479 else 12564955427233514781348234189078535) else (if s.val < 123 then 22944480726431636286697419657183239 else (if s.val < 124 then 19223925430168773877747464002338823 else 16507349603923761853309235273662471))) else (if s.val < 127 then (if s.val < 126 then 14775738497155660968428300478185479 else 5638510957848608404013599658344451) else (if s.val < 128 then 5957958970761348236911092654145539 else (if s.val < 129 then 6331916021139141792849123934732290 else 13438366681119242989848196920901635)))) else (if s.val < 135 then (if s.val < 132 then (if s.val < 131 then 32276926132972563576982996266254343 else 23996630791111963710302101156397063) else (if s.val < 133 then 19879300849724129027746573132496903 else (if s.val < 134 then 16507349603923761853309235273662471 else 14124166018520648906729982029463559))) else (if s.val < 137 then (if s.val < 136 then 22987580787602000949262462619746311 else 19879300849724129027746573132496903) else (if s.val < 138 then 17889088969734578003616857904381959 else (if s.val < 139 then 5923732400928418960525833166389252 else 6263462829489441867764528012328964))))) else (if s.val < 150 then (if s.val < 145 then (if s.val < 142 then (if s.val < 141 then 7150818416480994378674159095906308 else 6676717062981421523447111307231235) else (if s.val < 143 then 13803450136191954155557028282499076 else (if s.val < 144 then 16168886611982940306296474008813572 else 33307526356264674378913862054313991))) else (if s.val < 147 then (if s.val < 146 then 22987580787602000949262462619746311 else 19223925430168773877747464002338823) else (if s.val < 148 then 16579605770343754333116436919091207 else (if s.val < 149 then 23996630791111963710302101156397063 else 21661617880160479167174012018098183)))) else (if s.val < 155 then (if s.val < 152 then (if s.val < 151 then 6492907653412775624594422113501189 else 6868132309660524790372300553715717) else (if s.val < 153 then 7827744002625758047761795529048069 else (if s.val < 154 then 9357798569661333469429188705386501 else 7154621450488671694172575624069124))) else (if s.val < 158 then (if s.val < 156 then 14316848747759153125976689157865477 else (if s.val < 157 then 16786232593320598785696183062888453 else 19866624156338213260366379341578245)) else (if s.val < 159 then 35032799237836948720517464348164103 else (if s.val < 160 then 22944480726431636286697419657183239 else 19945218830842857387856045038108679)))))))) else (if s.val < 241 then (if s.val < 201 then (if s.val < 181 then (if s.val < 171 then (if s.val < 166 then (if s.val < 163 then (if s.val < 162 then 25844865662431591794290015338496007 else 7504493071762282993073930881728518) else (if s.val < 164 then 7935494371345040338809590647881734 else (if s.val < 165 then 9007927001580518185516144978296838 else 10714185052822715752867359054888966))) else (if s.val < 168 then (if s.val < 167 then 13040324360006638321378751587287046 else 7894929575107325264795541739405317) else (if s.val < 169 then 15112933510877111598097820388687878 else (if s.val < 170 then 17726829555087728970405299586334726 else 21034130621485388029595054862499846)))) else (if s.val < 176 then (if s.val < 173 then (if s.val < 172 then 24891592170483636406077642823958534 else 37791207553232328487479138822651911) else (if s.val < 174 then 24218469887937164623927032468733959 else (if s.val < 175 then 9228498285809369936520834312044551 else 7560269671575895950341915918991362))) else (if s.val < 178 then (if s.val < 177 then 9741896898585484350254985826533383 else 10139939142326798516969715856834563) else (if s.val < 179 then 10980391805807904562360020356825095 else (if s.val < 180 then 13527102215881664130276186216464388 else 12943983001431999168918683304067079))))) else (if s.val < 191 then (if s.val < 186 then (if s.val < 183 then (if s.val < 182 then 18046277525688045517122994125668357 else 15630135175794827515059963706736647) else (if s.val < 184 then 24317346363955453796326438372114438 else (if s.val < 185 then 19016030607211944483338140395765767 else 33398797217615035695246014486151175))) else (if s.val < 188 then (if s.val < 187 then 29060896161248028571343637135228935 else 31960013407962104257593501172105223) else (if s.val < 189 then 27051669273216211902944982590291975 else (if s.val < 190 then 22787291799337730013882805989146631 else 19173219223611757164895247972433927)))) else (if s.val < 196 then (if s.val < 193 then (if s.val < 192 then 16361569643453121943147620986781703 else 9061168400534607639921095974322182) else (if s.val < 194 then 27205055272687957950294923356930055 else (if s.val < 195 then 26700530176636716522959550531239943 else 27101107774771299304384242184617991))) else (if s.val < 198 then (if s.val < 197 then 28178610921573922288401978598883335 else 29920363125549417628058261754216455) else (if s.val < 199 then 6007397396154070956208067099754497 else (if s.val < 200 then 20756515046948110762810703252291590 else 17455552256521192646685019738210310)))))) else (if s.val < 221 then (if s.val < 211 then (if s.val < 206 then (if s.val < 203 then (if s.val < 202 then 14399246080295364813005403785789446 else 11824647224034641430588111241347078) else (if s.val < 204 then 9966271094720433001597167501049862 else (if s.val < 205 then 4623122628801924190198207129583618 else 7043068132386554048297743435169794))) else (if s.val < 208 then (if s.val < 207 then 15295475153788617149817679971876869 else 12646084902443022828717652659142661) else (if s.val < 209 then 10378257555510613236098162855247877 else (if s.val < 210 then 8717634962144422656547366902956037 else 4846229174336656141364933287739395)))) else (if s.val < 216 then (if s.val < 213 then (if s.val < 212 then 4181980123208416342560747704811522 else 8820314612405824571989337277726723) else (if s.val < 214 then 11478578437295848059488977138221060 else (if s.val < 215 then 9437660593743483051389046331801604 else 7921550199026464184426235672133636))) else (if s.val < 218 then (if s.val < 217 then 5334274765436805174762938912735236 else 4618052023983165397975982561820675) else (if s.val < 219 then 4181980123208416342560747704811522 else (if s.val < 220 then 11478578437295848059488977138221060 else 8820314612405824571989337277726723))))) else (if s.val < 231 then (if s.val < 226 then (if s.val < 223 then (if s.val < 222 then 7408151587459265214006574796767235 else 6219095088704626999206077964222469) else (if s.val < 224 then 5420475035266552515268546194833412 else (if s.val < 225 then 4933697095975558683808171054596099 else 4623122628801924190198207129583618))) else (if s.val < 228 then (if s.val < 227 then 15295475153788617149817679971876869 else 7043068132386554048297743435169794) else (if s.val < 229 then 7739008500504362859989498873249798 else (if s.val < 230 then 6800946843564470051692876612501509 else 6221630386278291011176827860287492)))) else (if s.val < 236 then (if s.val < 233 then (if s.val < 232 then 5854011627587271747435744742866947 else 5578931384473583747676968162689026) else (if s.val < 234 then 20756515046948110762810703252291590 else (if s.val < 235 then 46605184056499267456973285812600840 else 46371936317043046658815565565526024))) else (if s.val < 238 then (if s.val < 237 then 46411233495321528327178996762542088 else 46706596128696042201385605563154440) else (if s.val < 239 then 47491271985637031056185022597824520 else (if s.val < 240 then 20756515046948110762810703252291590 else 47491271985637031056185022597824520))))))) else (if s.val < 281 then (if s.val < 261 then (if s.val < 251 then (if s.val < 246 then (if s.val < 243 then (if s.val < 242 then 5578931384473583747676968162689026 else 15295475153788617149817679971876869) else (if s.val < 244 then 7043068132386554048297743435169794 else (if s.val < 245 then 46706596128696042201385605563154440 else 5854011627587271747435744742866947))) else (if s.val < 248 then (if s.val < 247 then 4623122628801924190198207129583618 else 11478578437295848059488977138221060) else (if s.val < 249 then 7408151587459265214006574796767235 else (if s.val < 250 then 8820314612405824571989337277726723 else 46411233495321528327178996762542088)))) else (if s.val < 256 then (if s.val < 253 then (if s.val < 252 then 6221630386278291011176827860287492 else 4933697095975558683808171054596099) else (if s.val < 254 then 4181980123208416342560747704811522 else (if s.val < 255 then 8820314612405824571989337277726723 else 7921550199026464184426235672133636))) else (if s.val < 258 then (if s.val < 257 then 9437660593743483051389046331801604 else 11478578437295848059488977138221060) else (if s.val < 259 then 46371936317043046658815565565526024 else (if s.val < 260 then 6800946843564470051692876612501509 else 5420475035266552515268546194833412))))) else (if s.val < 271 then (if s.val < 266 then (if s.val < 263 then (if s.val < 262 then 4618052023983165397975982561820675 else 4181980123208416342560747704811522) else (if s.val < 264 then 7043068132386554048297743435169794 else (if s.val < 265 then 8717634962144422656547366902956037 else 10378257555510613236098162855247877))) else (if s.val < 268 then (if s.val < 267 then 12646084902443022828717652659142661 else 15295475153788617149817679971876869) else (if s.val < 269 then 46605184056499267456973285812600840 else (if s.val < 270 then 9061168400534607639921095974322182 else 7739008500504362859989498873249798)))) else (if s.val < 276 then (if s.val < 273 then (if s.val < 272 then 6219095088704626999206077964222469 else 5334274765436805174762938912735236) else (if s.val < 274 then 4846229174336656141364933287739395 else (if s.val < 275 then 4623122628801924190198207129583618 else 6007397396154070956208067099754497))) else (if s.val < 278 then (if s.val < 277 then 29920363125549417628058261754216455 else 9966271094720433001597167501049862) else (if s.val < 279 then 28178610921573922288401978598883335 else (if s.val < 280 then 11824647224034641430588111241347078 else 27101107774771299304384242184617991)))))) else (if s.val < 301 then (if s.val < 291 then (if s.val < 286 then (if s.val < 283 then (if s.val < 282 then 14399246080295364813005403785789446 else 26700530176636716522959550531239943) else (if s.val < 284 then 17455552256521192646685019738210310 else (if s.val < 285 then 27205055272687957950294923356930055 else 20756515046948110762810703252291590))) else (if s.val < 288 then (if s.val < 287 then 16361569643453121943147620986781703 else 19173219223611757164895247972433927) else (if s.val < 289 then 22787291799337730013882805989146631 else (if s.val < 290 then 27051669273216211902944982590291975 else 31960013407962104257593501172105223)))) else (if s.val < 296 then (if s.val < 293 then (if s.val < 292 then 29060896161248028571343637135228935 else 30561794430814684387902499534667783) else (if s.val < 294 then 29988816303900932384471427270574087 else (if s.val < 295 then 30352632173655423415027892156891143 else 31667186185800335626458894379778055))) else (if s.val < 298 then (if s.val < 297 then 34218967427971068330305979254046727 else 38601236498340255835834906559119367) else (if s.val < 299 then 40808216465345918401729858575007752 else (if s.val < 300 then 39578595146175015285877105502453768 else 39576059882451268458499653366710280))))) else (if s.val < 311 then (if s.val < 306 then (if s.val < 303 then (if s.val < 302 then 40815822465661376405739264907673608 else 43745363643519646522334984615755784) else (if s.val < 304 then 43745363643519646522334984615755784 else (if s.val < 305 then 40815822465661376405739264907673608 else 39576059882451268458499653366710280))) else (if s.val < 308 then (if s.val < 307 then 39578595146175015285877105502453768 else 40808216465345918401729858575007752) else (if s.val < 309 then 38601236498340255835834906559119367 else (if s.val < 310 then 34218967427971068330305979254046727 else 31667186185800335626458894379778055)))) else (if s.val < 316 then (if s.val < 313 then (if s.val < 312 then 30352632173655423415027892156891143 else 29988816303900932384471427270574087) else (if s.val < 314 then 30561794430814684387902499534667783 else (if s.val < 315 then 42290100356720964964612256402767880 else 42290100356720964964612256402767880))) else (if s.val < 319 then (if s.val < 317 then 42201364923508346106547746500509703 else (if s.val < 318 then 42201364923508346106547746500509703 else 47383521660439115164765219331244040)) else (if s.val < 320 then 47383521660439115164765219331244040 else (if s.val < 321 then 43709869323954538373419504939040776 else 43709869323954538373419504939040776)))))))))
private def w_7_1 (s : Fin 322) : ℕ := (wp_7 s >>> 0) &&& 1048575
private def w_7_2 (s : Fin 322) : ℕ := (wp_7 s >>> 20) &&& 1048575
private def w_7_3 (s : Fin 322) : ℕ := (wp_7 s >>> 40) &&& 1048575
private def w_7_4 (s : Fin 322) : ℕ := (wp_7 s >>> 60) &&& 1048575
private def w_7_5 (s : Fin 322) : ℕ := (wp_7 s >>> 80) &&& 1048575
private def w_7_6 (s : Fin 322) : ℕ := (wp_7 s >>> 100) &&& 1048575
private lemma init_7_ok : ∀ v : Fin 8, initO1 7 v.val = (init_7 v).map st_7 := by decide
private lemma step_7_ok_b : ∀ a : Fin 21, ∀ b : Fin 16, (if h : 16 * a.val + b.val < 322 then let s : Fin 322 := ⟨16 * a.val + b.val, h⟩; decide (∀ v : Fin 8, stepO1 7 (st_7 s) v.val = (nxt_7 s v).map st_7) else true) = true := by decide
private lemma step_7_ok : ∀ s : Fin 322, ∀ v : Fin 8, stepO1 7 (st_7 s) v.val = (nxt_7 s v).map st_7 := by
  intro s
  have h := step_7_ok_b ⟨s.val / 16, by omega⟩ ⟨s.val % 16, by omega⟩
  have hlt : 16 * (s.val / 16) + s.val % 16 < 322 := by omega
  rw [dif_pos hlt] at h
  have hse : (⟨16 * (s.val / 16) + s.val % 16, hlt⟩ : Fin 322) = s := by ext; dsimp; omega
  rw [hse] at h
  exact of_decide_eq_true h
private lemma w_7_1_ok_b : ∀ a : Fin 21, ∀ b : Fin 16, (if h : 16 * a.val + b.val < 322 then let s : Fin 322 := ⟨16 * a.val + b.val, h⟩; decide (w_7_1 s = ∑ v : Fin 8, if (nxt_7 s v).isSome then 1 else 0) else true) = true := by decide
private lemma w_7_1_ok : ∀ s : Fin 322, w_7_1 s = ∑ v : Fin 8, if (nxt_7 s v).isSome then 1 else 0 := by
  intro s
  have h := w_7_1_ok_b ⟨s.val / 16, by omega⟩ ⟨s.val % 16, by omega⟩
  have hlt : 16 * (s.val / 16) + s.val % 16 < 322 := by omega
  rw [dif_pos hlt] at h
  have hse : (⟨16 * (s.val / 16) + s.val % 16, hlt⟩ : Fin 322) = s := by ext; dsimp; omega
  rw [hse] at h
  exact of_decide_eq_true h
private lemma w_7_2_ok_b : ∀ a : Fin 21, ∀ b : Fin 16, (if h : 16 * a.val + b.val < 322 then let s : Fin 322 := ⟨16 * a.val + b.val, h⟩; decide (w_7_2 s = ∑ v : Fin 8, Option.elim (nxt_7 s v) 0 w_7_1) else true) = true := by decide
private lemma w_7_2_ok : ∀ s : Fin 322, w_7_2 s = ∑ v : Fin 8, Option.elim (nxt_7 s v) 0 w_7_1 := by
  intro s
  have h := w_7_2_ok_b ⟨s.val / 16, by omega⟩ ⟨s.val % 16, by omega⟩
  have hlt : 16 * (s.val / 16) + s.val % 16 < 322 := by omega
  rw [dif_pos hlt] at h
  have hse : (⟨16 * (s.val / 16) + s.val % 16, hlt⟩ : Fin 322) = s := by ext; dsimp; omega
  rw [hse] at h
  exact of_decide_eq_true h
private lemma w_7_3_ok_b : ∀ a : Fin 21, ∀ b : Fin 16, (if h : 16 * a.val + b.val < 322 then let s : Fin 322 := ⟨16 * a.val + b.val, h⟩; decide (w_7_3 s = ∑ v : Fin 8, Option.elim (nxt_7 s v) 0 w_7_2) else true) = true := by decide
private lemma w_7_3_ok : ∀ s : Fin 322, w_7_3 s = ∑ v : Fin 8, Option.elim (nxt_7 s v) 0 w_7_2 := by
  intro s
  have h := w_7_3_ok_b ⟨s.val / 16, by omega⟩ ⟨s.val % 16, by omega⟩
  have hlt : 16 * (s.val / 16) + s.val % 16 < 322 := by omega
  rw [dif_pos hlt] at h
  have hse : (⟨16 * (s.val / 16) + s.val % 16, hlt⟩ : Fin 322) = s := by ext; dsimp; omega
  rw [hse] at h
  exact of_decide_eq_true h
private lemma w_7_4_ok_b : ∀ a : Fin 21, ∀ b : Fin 16, (if h : 16 * a.val + b.val < 322 then let s : Fin 322 := ⟨16 * a.val + b.val, h⟩; decide (w_7_4 s = ∑ v : Fin 8, Option.elim (nxt_7 s v) 0 w_7_3) else true) = true := by decide
private lemma w_7_4_ok : ∀ s : Fin 322, w_7_4 s = ∑ v : Fin 8, Option.elim (nxt_7 s v) 0 w_7_3 := by
  intro s
  have h := w_7_4_ok_b ⟨s.val / 16, by omega⟩ ⟨s.val % 16, by omega⟩
  have hlt : 16 * (s.val / 16) + s.val % 16 < 322 := by omega
  rw [dif_pos hlt] at h
  have hse : (⟨16 * (s.val / 16) + s.val % 16, hlt⟩ : Fin 322) = s := by ext; dsimp; omega
  rw [hse] at h
  exact of_decide_eq_true h
private lemma w_7_5_ok_b : ∀ a : Fin 21, ∀ b : Fin 16, (if h : 16 * a.val + b.val < 322 then let s : Fin 322 := ⟨16 * a.val + b.val, h⟩; decide (w_7_5 s = ∑ v : Fin 8, Option.elim (nxt_7 s v) 0 w_7_4) else true) = true := by decide
private lemma w_7_5_ok : ∀ s : Fin 322, w_7_5 s = ∑ v : Fin 8, Option.elim (nxt_7 s v) 0 w_7_4 := by
  intro s
  have h := w_7_5_ok_b ⟨s.val / 16, by omega⟩ ⟨s.val % 16, by omega⟩
  have hlt : 16 * (s.val / 16) + s.val % 16 < 322 := by omega
  rw [dif_pos hlt] at h
  have hse : (⟨16 * (s.val / 16) + s.val % 16, hlt⟩ : Fin 322) = s := by ext; dsimp; omega
  rw [hse] at h
  exact of_decide_eq_true h
private lemma w_7_6_ok_b : ∀ a : Fin 21, ∀ b : Fin 16, (if h : 16 * a.val + b.val < 322 then let s : Fin 322 := ⟨16 * a.val + b.val, h⟩; decide (w_7_6 s = ∑ v : Fin 8, Option.elim (nxt_7 s v) 0 w_7_5) else true) = true := by decide
private lemma w_7_6_ok : ∀ s : Fin 322, w_7_6 s = ∑ v : Fin 8, Option.elim (nxt_7 s v) 0 w_7_5 := by
  intro s
  have h := w_7_6_ok_b ⟨s.val / 16, by omega⟩ ⟨s.val % 16, by omega⟩
  have hlt : 16 * (s.val / 16) + s.val % 16 < 322 := by omega
  rw [dif_pos hlt] at h
  have hse : (⟨16 * (s.val / 16) + s.val % 16, hlt⟩ : Fin 322) = s := by ext; dsimp; omega
  rw [hse] at h
  exact of_decide_eq_true h
private lemma a_7_val : a 7 = 273124 := by
  have htot : (∑ v : Fin 8, Option.elim (init_7 v) 0 w_7_6) = 273124 := by decide
  rw [← htot]
  exact a_eq_dfa_sum 7 322 st_7 init_7 nxt_7 w_7_1 w_7_2 w_7_3 w_7_4 w_7_5 w_7_6 init_7_ok step_7_ok w_7_1_ok w_7_2_ok w_7_3_ok w_7_4_ok w_7_5_ok w_7_6_ok
private def st_8 (s : Fin 417) : DState := unpackState (if s.val < 208 then (if s.val < 104 then (if s.val < 52 then (if s.val < 26 then (if s.val < 13 then (if s.val < 6 then (if s.val < 3 then (if s.val < 1 then 16711680 else (if s.val < 2 then 4363720196209 else 4329393881330)) else (if s.val < 4 then 4260741251571 else (if s.val < 5 then 4123435992052 else 3848825473013))) else (if s.val < 9 then (if s.val < 7 then 3299604434934 else (if s.val < 8 then 2201162358775 else 16328)) else (if s.val < 11 then (if s.val < 10 then 16777281 else 16777282) else (if s.val < 12 then 16777283 else 16777284)))) else (if s.val < 19 then (if s.val < 16 then (if s.val < 14 then 16777285 else (if s.val < 15 then 16777286 else 16777287)) else (if s.val < 17 then 72 else (if s.val < 18 then 66846946 else 66584803))) else (if s.val < 22 then (if s.val < 20 then 66060516 else (if s.val < 21 then 65011941 else 62914790)) else (if s.val < 24 then (if s.val < 23 then 58720487 else 200) else (if s.val < 25 then 16646144 else 4363703418961))))) else (if s.val < 39 then (if s.val < 32 then (if s.val < 29 then (if s.val < 27 then 133693923 else (if s.val < 28 then 133169636 else 132121061)) else (if s.val < 30 then 130023910 else (if s.val < 31 then 125829607 else 456))) else (if s.val < 35 then (if s.val < 33 then 16515072 else (if s.val < 34 then 4329343549521 else 4329343549650)) else (if s.val < 37 then (if s.val < 36 then 267387876 else 266339301) else (if s.val < 38 then 264242150 else 260047847)))) else (if s.val < 45 then (if s.val < 42 then (if s.val < 40 then 968 else (if s.val < 41 then 16252928 else 4260623810641)) else (if s.val < 43 then 4260623810770 else (if s.val < 44 then 4260623811027 else 534775781))) else (if s.val < 48 then (if s.val < 46 then 532678630 else (if s.val < 47 then 528484327 else 1992)) else (if s.val < 50 then (if s.val < 49 then 15728640 else 4123184332881) else (if s.val < 51 then 4123184333010 else 4123184333267)))))) else (if s.val < 78 then (if s.val < 65 then (if s.val < 58 then (if s.val < 55 then (if s.val < 53 then 4123184333780 else (if s.val < 54 then 1069551590 else 1065357287)) else (if s.val < 56 then 4040 else (if s.val < 57 then 14680064 else 3848305377361))) else (if s.val < 61 then (if s.val < 59 then 3848305377490 else (if s.val < 60 then 3848305377747 else 3848305378260)) else (if s.val < 63 then (if s.val < 62 then 3848305379285 else 2139103207) else (if s.val < 64 then 8136 else 12582912)))) else (if s.val < 71 then (if s.val < 68 then (if s.val < 66 then 3298547466321 else (if s.val < 67 then 3298547466450 else 3298547466707)) else (if s.val < 69 then 3298547467220 else (if s.val < 70 then 3298547468245 else 3298547470294))) else (if s.val < 74 then (if s.val < 72 then 8388608 else (if s.val < 73 then 2199031644161 else 2199031644162)) else (if s.val < 76 then (if s.val < 75 then 2199031644163 else 2199031644164) else (if s.val < 77 then 2199031644165 else 2199031644166))))) else (if s.val < 91 then (if s.val < 84 then (if s.val < 81 then (if s.val < 79 then 2199031644167 else (if s.val < 80 then 16646177 else 16515106)) else (if s.val < 82 then 16252963 else (if s.val < 83 then 15728676 else 14680101))) else (if s.val < 87 then (if s.val < 85 then 12582950 else (if s.val < 86 then 8388647 else 16646145)) else (if s.val < 89 then (if s.val < 88 then 16515073 else 16515074) else (if s.val < 90 then 16252929 else 16252930)))) else (if s.val < 97 then (if s.val < 94 then (if s.val < 92 then 16252931 else (if s.val < 93 then 15728641 else 15728642)) else (if s.val < 95 then 15728643 else (if s.val < 96 then 15728644 else 14680065))) else (if s.val < 100 then (if s.val < 98 then 14680066 else (if s.val < 99 then 14680067 else 14680068)) else (if s.val < 102 then (if s.val < 101 then 14680069 else 12582913) else (if s.val < 103 then 12582914 else 12582915))))))) else (if s.val < 156 then (if s.val < 130 then (if s.val < 117 then (if s.val < 110 then (if s.val < 107 then (if s.val < 105 then 12582916 else (if s.val < 106 then 12582917 else 12582918)) else (if s.val < 108 then 8388609 else (if s.val < 109 then 8388610 else 8388611))) else (if s.val < 113 then (if s.val < 111 then 8388612 else (if s.val < 112 then 8388613 else 8388614)) else (if s.val < 115 then (if s.val < 114 then 8388615 else 4363703418881) else (if s.val < 116 then 4329343549490 else 83362083)))) else (if s.val < 123 then (if s.val < 120 then (if s.val < 118 then 82837796 else (if s.val < 119 then 81789221 else 79692070)) else (if s.val < 121 then 75497767 else (if s.val < 122 then 264 else 4329343549441))) else (if s.val < 126 then (if s.val < 124 then 4260623810611 else (if s.val < 125 then 149946916 else 148898341)) else (if s.val < 128 then (if s.val < 127 then 146801190 else 142606887) else (if s.val < 129 then 520 else 4260623810561))))) else (if s.val < 143 then (if s.val < 136 then (if s.val < 133 then (if s.val < 131 then 4123184332852 else (if s.val < 132 then 283116581 else 281019430)) else (if s.val < 134 then 276825127 else (if s.val < 135 then 1032 else 4123184332801))) else (if s.val < 139 then (if s.val < 137 then 3848305377333 else (if s.val < 138 then 549455910 else 545261607)) else (if s.val < 141 then (if s.val < 140 then 2056 else 3848305377281) else (if s.val < 142 then 3298547466294 else 1082134567)))) else (if s.val < 149 then (if s.val < 146 then (if s.val < 144 then 4104 else (if s.val < 145 then 3298547466241 else 2199031644215)) else (if s.val < 147 then 8200 else (if s.val < 148 then 65 else 65536))) else (if s.val < 152 then (if s.val < 150 then 16777329 else (if s.val < 151 then 50331842 else 50331843)) else (if s.val < 154 then (if s.val < 153 then 50331844 else 50331845) else (if s.val < 155 then 50331846 else 50331847)))))) else (if s.val < 182 then (if s.val < 169 then (if s.val < 162 then (if s.val < 159 then (if s.val < 157 then 4329343549442 else (if s.val < 158 then 4260623810562 else 4123184332802)) else (if s.val < 160 then 3848305377282 else (if s.val < 161 then 3298547466242 else 66))) else (if s.val < 165 then (if s.val < 163 then 194 else (if s.val < 164 then 131072 else 34359869521)) else (if s.val < 167 then (if s.val < 166 then 50331890 else 117440963) else (if s.val < 168 then 117440964 else 117440965)))) else (if s.val < 175 then (if s.val < 172 then (if s.val < 170 then 117440966 else (if s.val < 171 then 117440967 else 4260623810563)) else (if s.val < 173 then 4123184332803 else (if s.val < 174 then 3848305377283 else 3298547466243))) else (if s.val < 178 then (if s.val < 176 then 67 else (if s.val < 177 then 195 else 451)) else (if s.val < 180 then (if s.val < 179 then 262144 else 68719738961) else (if s.val < 181 then 68719739090 else 117441011))))) else (if s.val < 195 then (if s.val < 188 then (if s.val < 185 then (if s.val < 183 then 251659204 else (if s.val < 184 then 251659205 else 251659206)) else (if s.val < 186 then 251659207 else (if s.val < 187 then 4123184332804 else 3848305377284))) else (if s.val < 191 then (if s.val < 189 then 3298547466244 else (if s.val < 190 then 68 else 196)) else (if s.val < 193 then (if s.val < 192 then 452 else 964) else (if s.val < 194 then 524288 else 137439477841)))) else (if s.val < 201 then (if s.val < 198 then (if s.val < 196 then 137439477970 else (if s.val < 197 then 137439478227 else 251659252)) else (if s.val < 199 then 520095685 else (if s.val < 200 then 520095686 else 520095687))) else (if s.val < 204 then (if s.val < 202 then 3848305377285 else (if s.val < 203 then 3298547466245 else 69)) else (if s.val < 206 then (if s.val < 205 then 197 else 453) else (if s.val < 207 then 965 else 1989)))))))) else (if s.val < 312 then (if s.val < 260 then (if s.val < 234 then (if s.val < 221 then (if s.val < 214 then (if s.val < 211 then (if s.val < 209 then 1048576 else (if s.val < 210 then 274878955601 else 274878955730)) else (if s.val < 212 then 274878955987 else (if s.val < 213 then 274878956500 else 520095733))) else (if s.val < 217 then (if s.val < 215 then 1056968646 else (if s.val < 216 then 1056968647 else 3298547466246)) else (if s.val < 219 then (if s.val < 218 then 70 else 198) else (if s.val < 220 then 454 else 966)))) else (if s.val < 227 then (if s.val < 224 then (if s.val < 222 then 1990 else (if s.val < 223 then 4038 else 2097152)) else (if s.val < 225 then 549757911121 else (if s.val < 226 then 549757911250 else 549757911507))) else (if s.val < 230 then (if s.val < 228 then 549757912020 else (if s.val < 229 then 549757913045 else 1056968694)) else (if s.val < 232 then (if s.val < 231 then 2130714567 else 71) else (if s.val < 233 then 81 else 199))))) else (if s.val < 247 then (if s.val < 240 then (if s.val < 237 then (if s.val < 235 then 210 else (if s.val < 236 then 455 else 467)) else (if s.val < 238 then 967 else (if s.val < 239 then 980 else 1991))) else (if s.val < 243 then (if s.val < 241 then 2005 else (if s.val < 242 then 4039 else 4054)) else (if s.val < 245 then (if s.val < 244 then 8135 else 8151) else (if s.val < 246 then 4363703418897 else 50069666)))) else (if s.val < 253 then (if s.val < 250 then (if s.val < 248 then 49807523 else (if s.val < 249 then 49283236 else 48234661)) else (if s.val < 251 then 46137510 else (if s.val < 252 then 41943207 else 136))) else (if s.val < 256 then (if s.val < 254 then 4329343549458 else (if s.val < 255 then 4260623810579 else 4123184332820)) else (if s.val < 258 then (if s.val < 257 then 3848305377301 else 3298547466262) else (if s.val < 259 then 2199031644183 else 17)))))) else (if s.val < 286 then (if s.val < 273 then (if s.val < 266 then (if s.val < 263 then (if s.val < 261 then 33554562 else (if s.val < 262 then 33554563 else 33554564)) else (if s.val < 264 then 33554565 else (if s.val < 265 then 33554566 else 33554567))) else (if s.val < 269 then (if s.val < 267 then 130 else (if s.val < 268 then 18 else 67109123)) else (if s.val < 271 then (if s.val < 270 then 67109124 else 67109125) else (if s.val < 272 then 67109126 else 67109127)))) else (if s.val < 279 then (if s.val < 276 then (if s.val < 274 then 131 else (if s.val < 275 then 259 else 19)) else (if s.val < 277 then 134218244 else (if s.val < 278 then 134218245 else 134218246))) else (if s.val < 282 then (if s.val < 280 then 134218247 else (if s.val < 281 then 132 else 260)) else (if s.val < 284 then (if s.val < 283 then 516 else 20) else (if s.val < 285 then 268436485 else 268436486))))) else (if s.val < 299 then (if s.val < 292 then (if s.val < 289 then (if s.val < 287 then 268436487 else (if s.val < 288 then 133 else 261)) else (if s.val < 290 then 517 else (if s.val < 291 then 1029 else 21))) else (if s.val < 295 then (if s.val < 293 then 536872966 else (if s.val < 294 then 536872967 else 134)) else (if s.val < 297 then (if s.val < 296 then 262 else 518) else (if s.val < 298 then 1030 else 2054)))) else (if s.val < 305 then (if s.val < 302 then (if s.val < 300 then 22 else (if s.val < 301 then 1073745927 else 135)) else (if s.val < 303 then 263 else (if s.val < 304 then 519 else 1031))) else (if s.val < 308 then (if s.val < 306 then 2055 else (if s.val < 307 then 4103 else 23)) else (if s.val < 310 then (if s.val < 309 then 4329393881298 else 4260741251539) else (if s.val < 311 then 4123435992020 else 3848825472981))))))) else (if s.val < 364 then (if s.val < 338 then (if s.val < 325 then (if s.val < 318 then (if s.val < 315 then (if s.val < 313 then 3299604434902 else (if s.val < 314 then 2201162358743 else 33)) else (if s.val < 316 then 4363720196193 else (if s.val < 317 then 131073 else 34))) else (if s.val < 321 then (if s.val < 319 then 34359869441 else (if s.val < 320 then 4329393881314 else 262145)) else (if s.val < 323 then (if s.val < 322 then 262146 else 35) else (if s.val < 324 then 68719738881 else 68719738882)))) else (if s.val < 331 then (if s.val < 328 then (if s.val < 326 then 4260741251555 else (if s.val < 327 then 524289 else 524290)) else (if s.val < 329 then 524291 else (if s.val < 330 then 36 else 137439477761))) else (if s.val < 334 then (if s.val < 332 then 137439477762 else (if s.val < 333 then 137439477763 else 4123435992036)) else (if s.val < 336 then (if s.val < 335 then 1048577 else 1048578) else (if s.val < 337 then 1048579 else 1048580))))) else (if s.val < 351 then (if s.val < 344 then (if s.val < 341 then (if s.val < 339 then 37 else (if s.val < 340 then 274878955521 else 274878955522)) else (if s.val < 342 then 274878955523 else (if s.val < 343 then 274878955524 else 3848825472997))) else (if s.val < 347 then (if s.val < 345 then 2097153 else (if s.val < 346 then 2097154 else 2097155)) else (if s.val < 349 then (if s.val < 348 then 2097156 else 2097157) else (if s.val < 350 then 38 else 549757911041)))) else (if s.val < 357 then (if s.val < 354 then (if s.val < 352 then 549757911042 else (if s.val < 353 then 549757911043 else 549757911044)) else (if s.val < 355 then 549757911045 else (if s.val < 356 then 3299604434918 else 4194304))) else (if s.val < 360 then (if s.val < 358 then 4194305 else (if s.val < 359 then 4194306 else 4194307)) else (if s.val < 362 then (if s.val < 361 then 4194308 else 4194309) else (if s.val < 363 then 4194310 else 39)))))) else (if s.val < 390 then (if s.val < 377 then (if s.val < 370 then (if s.val < 367 then (if s.val < 365 then 16777313 else (if s.val < 366 then 1099515822081 else 50331874)) else (if s.val < 368 then 1099515822082 else (if s.val < 369 then 117440995 else 1099515822083))) else (if s.val < 373 then (if s.val < 371 then 251659236 else (if s.val < 372 then 1099515822084 else 520095717)) else (if s.val < 375 then (if s.val < 374 then 1099515822085 else 1056968678) else (if s.val < 376 then 1099515822086 else 1099515822161)))) else (if s.val < 383 then (if s.val < 380 then (if s.val < 378 then 1099515822290 else (if s.val < 379 then 1099515822547 else 1099515823060)) else (if s.val < 381 then 1099515824085 else (if s.val < 382 then 1099515826134 else 2130714599))) else (if s.val < 386 then (if s.val < 384 then 16777297 else (if s.val < 385 then 50331858 else 117440979)) else (if s.val < 388 then (if s.val < 387 then 251659220 else 520095701) else (if s.val < 389 then 1056968662 else 2130714583))))) else (if s.val < 403 then (if s.val < 396 then (if s.val < 393 then (if s.val < 391 then 66846962 else (if s.val < 392 then 133693939 else 267387892)) else (if s.val < 394 then 534775797 else (if s.val < 395 then 1069551606 else 2139103223))) else (if s.val < 399 then (if s.val < 397 then 4363703418993 else (if s.val < 398 then 4329343549682 else 4260623811059)) else (if s.val < 401 then (if s.val < 400 then 4123184333812 else 3848305379317) else (if s.val < 402 then 3298547470326 else 4363703418913)))) else (if s.val < 410 then (if s.val < 406 then (if s.val < 404 then 4329343549474 else (if s.val < 405 then 4260623810595 else 4123184332836)) else (if s.val < 408 then (if s.val < 407 then 3848305377317 else 3298547466278) else (if s.val < 409 then 2199031644199 else 33423457))) else (if s.val < 413 then (if s.val < 411 then 2199031652311 else (if s.val < 412 then 4363703418929 else 2130714615)) else (if s.val < 415 then (if s.val < 414 then 4363720196177 else 2201162358759) else (if s.val < 416 then 33423473 else 2199031652343)))))))))
private def init_8 (v : Fin 9) : Option (Fin 417) := (if v.val < 4 then (if v.val < 2 then (if v.val < 1 then some ⟨0, by decide⟩ else some ⟨1, by decide⟩) else (if v.val < 3 then some ⟨2, by decide⟩ else some ⟨3, by decide⟩)) else (if v.val < 6 then (if v.val < 5 then some ⟨4, by decide⟩ else some ⟨5, by decide⟩) else (if v.val < 7 then some ⟨6, by decide⟩ else (if v.val < 8 then some ⟨7, by decide⟩ else some ⟨8, by decide⟩))))
private def nxt_8 (s : Fin 417) (v : Fin 9) : Option (Fin 417) := unpackNxt 417 (if s.val < 208 then (if s.val < 104 then (if s.val < 52 then (if s.val < 26 then (if s.val < 13 then (if s.val < 6 then (if s.val < 3 then (if s.val < 1 then 20570645708979648896968704 else (if s.val < 2 then 29041398665966610699782145 else 38722259188237424164628505)) else (if s.val < 4 then 48403119710508204392744993 else (if s.val < 5 then 58083980232736171287947305 else 67764840702133669620402225))) else (if s.val < 9 then (if s.val < 7 then 77445637867764925261211705 else (if s.val < 8 then 10889859045813161814984769 else 93356752691971145933896)) else (if s.val < 11 then (if s.val < 10 then 101628972376528725819393 else 101628972376528725826585) else (if s.val < 12 then 101628972376528734216225 else 101628972376539473733673)))) else (if s.val < 19 then (if s.val < 16 then (if s.val < 14 then 101628972390836349269041 else (if s.val < 15 then 101628991535537111270457 else 101654361443640928213057)) else (if s.val < 17 then 134717851114759045361736 else (if s.val < 18 then 147631940063784075939400729 else 156102693020771037706578977))) else (if s.val < 22 then (if s.val < 20 then 163363338412474107016906793 else (if s.val < 21 then 169413876238849382832807985 else 174254306454948793303577657)) else (if s.val < 24 then (if s.val < 23 then 177884585342037174288270401 else 134717851114759045325896) else (if s.val < 25 then 20570645708979648897110016 else 29198570839973204717623445))))) else (if s.val < 39 then (if s.val < 32 then (if s.val < 29 then (if s.val < 27 then 156102693020771037777882145 else (if s.val < 28 then 163363338412474107087161385 else 169413876238849382900965425)) else (if s.val < 30 then 174254306454948793368589369 else (if s.val < 31 then 177884585342037174349087809 else 134717851114759008625736))) else (if s.val < 35 then (if s.val < 33 then 20570645708979649055444992 else (if s.val < 34 then 29198570839973204730206357 else 38887703581928575786456228)) else (if s.val < 37 then (if s.val < 36 then 163363338412474192986507305 else 169413876238849466652827697) else (if s.val < 38 then 174254306454948873899226169 else 177884585342037250584757313)))) else (if s.val < 45 then (if s.val < 42 then (if s.val < 40 then 134717851114721427661896 else (if s.val < 41 then 20570645708979825149104128 else 29198570839973231573751957)) else (if s.val < 43 then 38887703581928587597616292 else (if s.val < 44 then 48576836323883946855289011 else 169413876238949522210955313))) else (if s.val < 48 then (if s.val < 46 then 174254306455045630922470457 else (if s.val < 47 then 177884585342129609561490497 else 134717851076238520689736)) else (if s.val < 50 then (if s.val < 49 then 20570645709174438707220480 else 29198570840015013015607445) else (if s.val < 51 then 38887703581954975876682916 else 48576836323894941971566771)))))) else (if s.val < 78 then (if s.val < 65 then (if s.val < 58 then (if s.val < 55 then (if s.val < 53 then 58265969065839317924121794 else (if s.val < 54 then 174254306568761521513575481 else 177884585451341900525225025)) else (if s.val < 56 then 134717811669741781197896 else (if s.val < 57 then 20570645923095421007319040 else 29198570897435908264581269))) else (if s.val < 61 then (if s.val < 59 then 38887703623613272429860004 else (if s.val < 60 then 48576836349790639828947123 else 58265969075972417085705410)) else (if s.val < 63 then (if s.val < 62 then 67955101807794688992954577 else 177884712272707407278392385) else (if s.val < 64 then 134677459417080541553736 else 20570879966160856197255168)))) else (if s.val < 71 then (if s.val < 68 then (if s.val < 66 then 29198644684412203102787733 else (if s.val < 67 then 38887761269688502772208804 else 48576877854964805675438259)) else (if s.val < 69 then 58265994440245518436338882 else (if s.val < 70 then 67955111031166725847730385 else 77644234549750060061787360))) else (if s.val < 74 then (if s.val < 72 then 20825887756235817038794752 else (if s.val < 73 then 29290730830828161184539648 else 38964499725035134579352576)) else (if s.val < 76 then (if s.val < 75 then 48638268619242170175693824 else 58312037513498620444517376) else (if s.val < 77 then 67985806443733290197427200 else 77659597242321850554622976))))) else (if s.val < 91 then (if s.val < 84 then (if s.val < 81 then (if s.val < 79 then 11169857755137963357086720 else (if s.val < 80 then 306156031115968646820911104 else 147631940063784076083986432)) else (if s.val < 82 then 156102693020771178273308672 else (if s.val < 83 then 163363338412611447090577408 else 169413876373851716433477632))) else (if s.val < 87 then (if s.val < 85 then 174254440080017379540598784 else (if s.val < 86 then 178017868713116298209394688 else 306172575555337761980682240)) else (if s.val < 89 then (if s.val < 88 then 306172575555337761986973696 else 147811565405505897673785344) else (if s.val < 90 then 306172575555337774871875584 else 147811565405505904116236288)))) else (if s.val < 97 then (if s.val < 94 then (if s.val < 92 then 156282318362492859188248576 else (if s.val < 93 then 306172575555357566081175552 else 147811565405519098255769600)) else (if s.val < 95 then 156282318362499456258015232 else (if s.val < 96 then 163544145499864887940087808 else 306172575582379163845398528))) else (if s.val < 100 then (if s.val < 98 then 147811565425785296578936832 else (if s.val < 99 then 156282318376010255140126720 else 163544145506620287381143552)) else (if s.val < 102 then (if s.val < 101 then 169597046817302625986281472 else 306172610170024302050807808) else (if s.val < 103 then 147811593095901407143264256 else 156282339128597338063372288))))))) else (if s.val < 156 then (if s.val < 130 then (if s.val < 117 then (if s.val < 110 then (if s.val < 107 then (if s.val < 105 then 163544159341678342663307264 else (if s.val < 106 then 169597053734831653627363328 else 174441021978793924014112768)) else (if s.val < 108 then 306215111468370128857731072 else (if s.val < 109 then 147847010844522929482366976 else 156310673327494555934654464))) else (if s.val < 113 then (if s.val < 111 then 163565409990851256066768896 else (if s.val < 112 then 169611220834280262563004416 else 174448105528518228481933312)) else (if s.val < 115 then (if s.val < 114 then 178075717702531451363262464 else 29198570839973204717708288) else (if s.val < 116 then 38722259188237424485704704 else 156102693020771037777756160)))) else (if s.val < 123 then (if s.val < 120 then (if s.val < 118 then 163363338412474107087028224 else (if s.val < 119 then 169413876238849382900826112 else 174254306454948793368444928)) else (if s.val < 121 then 177884585342037174348939264 else (if s.val < 122 then 134717851114759008550912 else 29198570839973204730291200))) else (if s.val < 126 then (if s.val < 124 then 48403119710508533167662080 else (if s.val < 125 then 163363338412474192820699136 else 169413876238849466485964800)) else (if s.val < 128 then (if s.val < 127 then 174254306454948873731309568 else 177884585342037250415788032) else (if s.val < 129 then 134717851114721349992448 else 29198570839973231573836800))))) else (if s.val < 143 then (if s.val < 136 then (if s.val < 133 then (if s.val < 131 then 58083980233072829279740928 else (if s.val < 132 then 169413876238949336286756864 else 174254306455045443923476480)) else (if s.val < 134 then 177884585342129421487702016 else (if s.val < 135 then 134717851076157912383488 else 29198570840015013015692288))) else (if s.val < 139 then (if s.val < 137 then 67764841046863749112374272 else (if s.val < 138 then 174254306568554626328559616 else 177884585451133904753786880)) else (if s.val < 141 then (if s.val < 140 then 134717811586098289180672 else 29198570897435908264666112) else (if s.val < 142 then 77445990863477321587991552 else 177884712043941730417901568)))) else (if s.val < 149 then (if s.val < 146 then (if s.val < 144 then 134677372639144222654464 else (if s.val < 145 then 29198644684412203102872576 else 11251318576967464737022976)) else (if s.val < 147 then 93266738036675492970496 else (if s.val < 148 then 322709 else 10240))) else (if s.val < 152 then (if s.val < 150 then 101628972376528726061057 else (if s.val < 151 then 101628972376528725855257 else 101628972376528734252065)) else (if s.val < 154 then (if s.val < 153 then 101628972376539473774633 else 101628972390836349313073) else (if s.val < 155 then 101628991535537111315513 else 101654361443640928257089)))))) else (if s.val < 182 then (if s.val < 169 then (if s.val < 162 then (if s.val < 159 then (if s.val < 157 then 38887703581928575858877440 else (if s.val < 158 then 38887703581928587670037504 else 38887703581954975949104128)) else (if s.val < 160 then 38887703623613272502281216 else (if s.val < 161 then 38887761269688502844630016 else 333771940))) else (if s.val < 165 then (if s.val < 163 then 333773988 else (if s.val < 164 then 11685888 else 158488725)) else (if s.val < 167 then (if s.val < 166 then 101628972376528976373785 else 101628972376528805555233) else (if s.val < 168 then 101628972376539544029225 else 101628972390836417470513)))) else (if s.val < 175 then (if s.val < 172 then (if s.val < 170 then 101628991535537176327225 else (if s.val < 171 then 101654361443640989074497 else 48576836323884005967766528)) else (if s.val < 173 then 48576836323895001084044288 else (if s.val < 174 then 48576836349790698941424640 else 48576877854964864787915776))) else (if s.val < 178 then (if s.val < 176 then 347156579507 else (if s.val < 177 then 347156582579 else 347159728307)) else (if s.val < 180 then (if s.val < 179 then 13054922752 else 163379828885) else (if s.val < 181 then 179489117348 else 101628972376790670542881))))) else (if s.val < 195 then (if s.val < 188 then (if s.val < 185 then (if s.val < 183 then 101628972376625443375145 else (if s.val < 184 then 101628972390920169332785 else 101628991535617706964025)) else (if s.val < 186 then 101654361443717224744001 else (if s.val < 187 then 58265969065884440891466752 else 58265969076017540053050368))) else (if s.val < 191 then (if s.val < 189 then 58265994440290641403683840 else (if s.val < 190 then 363192442494146 else 363192442498242)) else (if s.val < 193 then (if s.val < 192 then 363192446692546 else 363196741659842) else (if s.val < 194 then 14482799742976 else 168415502424213)))) else (if s.val < 201 then (if s.val < 198 then (if s.val < 196 then 184909253743780 else (if s.val < 197 then 201406238871731 else 101628972652465302317097)) else (if s.val < 199 then 101628972490975727460401 else (if s.val < 200 then 101628991632374730208313 else 101654361536076201477185))) else (if s.val < 204 then (if s.val < 202 then 67955101838222600648762368 else (if s.val < 203 then 67955111061594637503538176 else 382052065553497297)) else (if s.val < 206 then (if s.val < 205 then 382052065553502417 else 382052065558745297) else (if s.val < 207 then 382052070927454417 else 382057568485593297)))))))) else (if s.val < 312 then (if s.val < 260 then (if s.val < 234 then (if s.val < 221 then (if s.val < 214 then (if s.val < 211 then (if s.val < 209 then 15971695053656064 else (if s.val < 210 then 173598782598043797 else 190488381789213860)) else (if s.val < 212 then 207377984214192307 else (if s.val < 213 then 224271996496841922 else 101629265077486912325681))) else (if s.val < 217 then (if s.val < 215 then 101629105348265321313337 else (if s.val < 216 then 101654470748367165211713 else 77644249551252524207678464)) else (if s.val < 219 then (if s.val < 218 then 403915848682882557152 else 403915848682882563296) else (if s.val < 220 then 403915848682888854752 else 403915848689331305696)))) else (if s.val < 227 then (if s.val < 224 then (if s.val < 222 then 403915855286401072352 else (if s.val < 223 then 403922610685842128096 else 17523715246456459264)) else (if s.val < 225 then 178933852891908298901 else (if s.val < 226 then 196228802461506376868 else 213523752034338263219))) else (if s.val < 230 then (if s.val < 228 then 230818706017027820738 else (if s.val < 229 then 248119300494367869137 else 101941389310266329589817)) else (if s.val < 232 then (if s.val < 231 then 101781292113873918379073 else 430154268420386898418021) else (if s.val < 233 then 373909 else 430154268420386898426213))))) else (if s.val < 247 then (if s.val < 240 then (if s.val < 237 then (if s.val < 235 then 384996516 else (if s.val < 236 then 430154268420386907863397 else 396400709811)) else (if s.val < 238 then 430154268420397645281637 else (if s.val < 239 then 408130546764994 else 430154268432492273187173))) else (if s.val < 243 then (if s.val < 241 then 420195089083746513 else (if s.val < 242 then 430154281943291155298661 else 432603646238862312672)) else (if s.val < 245 then (if s.val < 244 then 430169269922851044309349 else 452607436135614615250277) else (if s.val < 246 then 29198570839973204717862912 else 147631940063784075939400704)))) else (if s.val < 253 then (if s.val < 250 then (if s.val < 248 then 156102693020771037706578944 else (if s.val < 249 then 163363338412474107016906752 else 169413876238849382832807936)) else (if s.val < 251 then 174254306454948793303577600 else (if s.val < 252 then 177884585342037174288270336 else 134717851114759045325824))) else (if s.val < 256 then (if s.val < 254 then 38887703581928576016163840 else (if s.val < 255 then 48576836323884165955298304 else 58265969066047168612377600)) else (if s.val < 258 then (if s.val < 257 then 67955102003729886954628096 else 77644417877792196807336960) else (if s.val < 259 then 11341043540141987996083200 else 10240)))))) else (if s.val < 286 then (if s.val < 273 then (if s.val < 266 then (if s.val < 263 then (if s.val < 261 then 101628972376528725855232 else (if s.val < 262 then 101628972376528734252032 else 101628972376539473774592)) else (if s.val < 264 then 101628972390836349313024 else (if s.val < 265 then 101628991535537111315456 else 101654361443640928257024))) else (if s.val < 269 then (if s.val < 267 then 333773824 else (if s.val < 268 then 158573568 else 101628972376528805429248)) else (if s.val < 271 then (if s.val < 270 then 101628972376539543896064 else 101628972390836417331200) else (if s.val < 272 then 101628991535537176182784 else 101654361443640988925952)))) else (if s.val < 279 then (if s.val < 276 then (if s.val < 274 then 347156582400 else (if s.val < 275 then 347159396352 else 179561538560)) else (if s.val < 277 then 101628972376625277566976 else (if s.val < 278 then 101628972390920002469888 else 101628991535617539047424))) else (if s.val < 282 then (if s.val < 280 then 101654361443717055774720 else (if s.val < 281 then 363192442498048 else 363192446353408)) else (if s.val < 284 then (if s.val < 283 then 363196393193472 else 201465351349248) else (if s.val < 285 then 101628972490789803261952 else 101628991632187731214336))))) else (if s.val < 299 then (if s.val < 292 then (if s.val < 289 then (if s.val < 287 then 101654361535888127688704 else (if s.val < 288 then 382052065553502208 else 382052065558396928)) else (if s.val < 290 then 382052070569541632 else (if s.val < 291 then 382057200907976704 else 224317119464186880))) else (if s.val < 295 then (if s.val < 293 then 101629105141370136297472 else (if s.val < 294 then 101654470540371393773568 else 403915848682882563072)) else (if s.val < 297 then (if s.val < 296 then 403915848682888495104 else 403915848688961847296) else (if s.val < 298 then 403915854907000750080 else 403922221079325573120)))) else (if s.val < 305 then (if s.val < 302 then (if s.val < 300 then 248149728406023676928 else (if s.val < 301 then 101781063348197057888256 else 430154268420386898425856)) else (if s.val < 303 then 430154268420386907488256 else (if s.val < 304 then 430154268420397259030528 else 430154268432094602461184))) else (if s.val < 308 then (if s.val < 306 then 430154281533875159040000 else (if s.val < 307 then 430168848426869888909312 else 272997095916257026483200)) else (if s.val < 310 then (if s.val < 309 then 38722259188237424571475993 else 48403119710508621004572705) else (if s.val < 311 then 58083980233162781799524393 else 67764841138982833475340337))))))) else (if s.val < 364 then (if s.val < 338 then (if s.val < 325 then (if s.val < 318 then (if s.val < 315 then (if s.val < 313 then 77446085201308712717838393 else (if s.val < 314 then 11347928594651517400713281 else 101628972376528725855232)) else (if s.val < 316 then 29041398665966610700186625 else (if s.val < 317 then 273944576 else 101628972376528805429248))) else (if s.val < 321 then (if s.val < 319 then 158573568 else (if s.val < 320 then 38722259188237424578816025 else 281600593920)) else (if s.val < 323 then (if s.val < 322 then 289117569024 else 101628972376625277566976) else (if s.val < 324 then 163379913728 else 179561538560)))) else (if s.val < 331 then (if s.val < 328 then (if s.val < 326 then 48403119710508628520765473 else (if s.val < 327 then 289466043600896 else 297163699519488)) else (if s.val < 329 then 304861073637376 else (if s.val < 330 then 101628972490789803261952 else 168415502509056))) else (if s.val < 334 then (if s.val < 332 then 184909326164992 else (if s.val < 333 then 201465351349248 else 58083980233170478380918825)) else (if s.val < 336 then (if s.val < 335 then 297546832659353600 else 305429232593403904) else (if s.val < 337 then 313311632245653504 else 321193734752436224))))) else (if s.val < 351 then (if s.val < 344 then (if s.val < 341 then (if s.val < 339 then 101629105141370136297472 else (if s.val < 340 then 173598782598128640 else 190488381861635072)) else (if s.val < 342 then 207378043326669824 else (if s.val < 343 then 224317119464186880 else 67764841146864132823238705))) else (if s.val < 347 then (if s.val < 345 then 305848767151238025216 else (if s.val < 346 then 313920344683978948608 else 321991922216438071296)) else (if s.val < 349 then (if s.val < 348 then 330063499451751727104 else 338134763622604210176) else (if s.val < 350 then 101781063348197057888256 else 178933852891908383744)))) else (if s.val < 357 then (if s.val < 354 then (if s.val < 352 then 196228802461578798080 else (if s.val < 353 then 213523752093450740736 else 230818751139995165696)) else (if s.val < 355 then 248149728406023676928 else (if s.val < 356 then 77446093271759244965767225 else 19141032712160227250176))) else (if s.val < 360 then (if s.val < 358 then 314377807523120850145280 else (if s.val < 359 then 322643102916647829110784 else 330908398310174526275584)) else (if s.val < 362 then (if s.val < 361 then 339173693703404077973504 else 347438988783569168498688) else (if s.val < 363 then 355703954287322856423424 else 93266738036675492970496)))))) else (if s.val < 390 then (if s.val < 377 then (if s.val < 370 then (if s.val < 367 then (if s.val < 365 then 101628972376528726150145 else (if s.val < 366 then 184425013661102909924352 else 101628972376529064545305)) else (if s.val < 368 then 202135042020369254032384 else (if s.val < 369 then 101628972376875624164385 else 219845070379697799668736))) else (if s.val < 373 then (if s.val < 371 then 101628972731767699146793 else (if s.val < 372 then 237555098788441017787392 else 101629336156645637627953)) else (if s.val < 375 then (if s.val < 374 then 255265163175403719992320 else 102001498994253332886585) else (if s.val < 376 then 272997095916257026483200 else 184425013661102909839509)))) else (if s.val < 383 then (if s.val < 380 then (if s.val < 378 then 202135042020369181611172 else (if s.val < 379 then 219845070379638687191219 else 237555098743318050442434)) else (if s.val < 381 then 255265132747492064184529 else (if s.val < 382 then 272982094413792880592096 else 483112385605597769385025))) else (if s.val < 386 then (if s.val < 384 then 101628972376528726157313 else (if s.val < 385 then 101628972376528659703833 else 101628972376469621737505)) else (if s.val < 388 then (if s.val < 387 then 101628972324810837239849 else 101628928433414766381105) else (if s.val < 389 then 101593207015875061803065 else 74459208420956864317505))))) else (if s.val < 403 then (if s.val < 396 then (if s.val < 393 then (if s.val < 391 then 147631940063784075820820505 else (if s.val < 392 then 156102693020770908800845857 else 163363338412335516961777705)) else (if s.val < 394 then 169413876091309169820354609 else (if s.val < 395 then 174254150766592652141979705 else 177721622152631987924437057))) else (if s.val < 399 then (if s.val < 397 then 29041398665966610699782293 else (if s.val < 398 then 38722259188237424164770980 else 48403119710508204545986739)) else (if s.val < 401 then (if s.val < 400 then 58083980232736335731035330 else 67764840702309763447474385) else (if s.val < 402 then 77445638055974007635936480 else 29041398665966610699806720)))) else (if s.val < 410 then (if s.val < 406 then (if s.val < 404 then 38722259188237424198394880 else (if s.val < 405 then 48403119710508247552336896 else 58083980232789155279774720)) else (if s.val < 408 then (if s.val < 407 then 67764840765388772401718272 else 77445711856473206731023360) else (if s.val < 409 then 11365835964177053633455104 else 306156031115968646821081089))) else (if s.val < 413 then (if s.val < 411 then 11368357561288799526708581 else (if s.val < 412 then 29041398665966610700204032 else 490027458913485643122753)) else (if s.val < 415 then (if s.val < 414 then 29041398665966610700206081 else 11372721018686583038085185) else (if s.val < 416 then 306156031115968646820661249 else 10890217954898247948821861))))))))) v.val
private def wp_8 (s : Fin 417) : ℕ := (if s.val < 208 then (if s.val < 104 then (if s.val < 52 then (if s.val < 26 then (if s.val < 13 then (if s.val < 6 then (if s.val < 3 then (if s.val < 1 then 53659660292335751750502323817807880 else (if s.val < 2 then 92998668623983515711760909762297865 else 92733729672714337923748205320732681)) else (if s.val < 4 then 92842747706540934068208256351731721 else (if s.val < 5 then 92922609733040944512778205278502921 else 92842747706540934068208256351731721))) else (if s.val < 9 then (if s.val < 7 then 92733729672714337923748205320732681 else (if s.val < 8 then 92998668623983515711760909762297865 else 53659660292335751750502323817807880)) else (if s.val < 11 then (if s.val < 10 then 55363382360543068883135680803241992 else 48364682178085594495092509631315976) else (if s.val < 12 then 41445844002785317437783021567606792 else 34956739452289045034059083266654216)))) else (if s.val < 19 then (if s.val < 16 then (if s.val < 14 then 29228225390075865597130132140589064 else (if s.val < 15 then 24579749826640666167742898228953096 else 21325690170077422021959629365313544)) else (if s.val < 17 then 19780423826062257949534819640672264 else (if s.val < 18 then 72016511657764677738430362800881673 else 61628113037687713294036212847214601))) else (if s.val < 22 then (if s.val < 20 then 52596100848788286301989547846664201 else (if s.val < 21 then 44803851192324059774932479353290761 else 38342634917556090716159897444024329)) else (if s.val < 24 then (if s.val < 23 then 33460911586859368567027940018094089 else 20741303193806241593227017358147592) else (if s.val < 25 then 44947096119975848967733763557556232 else 58801251993661395452644995676241929))))) else (if s.val < 39 then (if s.val < 32 then (if s.val < 29 then (if s.val < 27 then 65494448125171500562898011204616201 else (if s.val < 28 then 55917346081459857829822383780790281 else 47689024541145858709942145348796425)) else (if s.val < 30 then 40900754353490560206552185985564681 else (if s.val < 31 then 35800995080868951761008643590324233 else 22972368716853381639001928445722632))) else (if s.val < 35 then (if s.val < 33 then 37479365036512853057924080046440456 else (if s.val < 34 then 50981113985306505510188000647053321 else 57427118427484278616245953954316297)) else (if s.val < 37 then (if s.val < 36 then 61083023282007419373084065083162633 else 52195523313517848446363084930416649) else (if s.val < 38 then 44912869304730871087842569276620809 else 39483520818021476738878656021004297)))) else (if s.val < 45 then (if s.val < 42 then (if s.val < 40 then 26490099846962013665161755446214664 else (if s.val < 41 then 31321117238274446293069911571824648 else 44537644753659708580804383928745993)) else (if s.val < 43 then 50413206329020701357803440748625929 else (if s.val < 44 then 58365179970785076358376671748816905 else 58365179970785076358376671748816905))) else (if s.val < 48 then (if s.val < 46 then 50413206329020701357803440748625929 else (if s.val < 47 then 44537644753659708580804383928745993 else 31321117238274446293069911571824648)) else (if s.val < 50 then (if s.val < 49 then 26490099846962013665161755446214664 else 39483520818021476738878656021004297) else (if s.val < 51 then 44912869304730871087842569276620809 else 52195523313517848446363084930416649)))))) else (if s.val < 78 then (if s.val < 65 then (if s.val < 58 then (if s.val < 55 then (if s.val < 53 then 61083023282007419373084065083162633 else (if s.val < 54 then 57427118427484278616245953954316297 else 50981113985306505510188000647053321)) else (if s.val < 56 then 37479365036512853057924080046440456 else (if s.val < 57 then 22972368716853381639001928445722632 else 35800995080868951761008643590324233))) else (if s.val < 61 then (if s.val < 59 then 40900754353490560206552185985564681 else (if s.val < 60 then 47689024541145858709942145348796425 else 55917346081459857829822383780790281)) else (if s.val < 63 then (if s.val < 62 then 65494448125171500562898011204616201 else 58801251993661395452644995676241929) else (if s.val < 64 then 44947096119975848967733763557556232 else 20741303193806241593227017358147592)))) else (if s.val < 71 then (if s.val < 68 then (if s.val < 66 then 33460911586859368567027940018094089 else (if s.val < 67 then 38342634917556090716159897444024329 else 44803851192324059774932479353290761)) else (if s.val < 69 then 52596100848788286301989547846664201 else (if s.val < 70 then 61628113037687713294036212847214601 else 72016511657764677738430362800881673))) else (if s.val < 74 then (if s.val < 72 then 19780423826062257949534819640672264 else (if s.val < 73 then 21325690170077422021959629365313544 else 24579749826640666167742898228953096)) else (if s.val < 76 then (if s.val < 75 then 29228225390075865597130132140589064 else 34956739452289045034059083266654216) else (if s.val < 77 then 41445844002785317437783021567606792 else 48364682178085594495092509631315976))))) else (if s.val < 91 then (if s.val < 84 then (if s.val < 81 then (if s.val < 79 then 55363382360543068883135680803241992 else (if s.val < 80 then 65931787691053619964907815015809032 else 49137949240070830642319949214777351)) else (if s.val < 82 then 37279075581603007072441456449814534 else (if s.val < 83 then 28623555657239108825102575083716613 else 22069800862058081012522180026564612))) else (if s.val < 87 then (if s.val < 85 then 16966238641262558420075813259968515 else (if s.val < 86 then 12968067954219188289707118754267138 else 38201925733571771676020116299972616)) else (if s.val < 89 then (if s.val < 88 then 31904236407993902045573807093055496 else 26831097570698933178627929564774407) else (if s.val < 90 then 26677712012485302675637979845754888 else 22301781168520880215140863429312519)))) else (if s.val < 97 then (if s.val < 94 then (if s.val < 92 then 19449566661560481449059006873075718 else (if s.val < 93 then 22561649728951238458028575825068040 else 18718132267646688534660534233989127)) else (if s.val < 95 then 16251283639869760134238499612131334 else (if s.val < 96 then 14717426059378239412986860678414341 else 19562387821273187527971859058393096))) else (if s.val < 100 then (if s.val < 98 then 16102968589760803254632663147872263 else (if s.val < 99 then 13912467865369195334440527944744966 else 12570025576287035511690670349746181)) else (if s.val < 102 then (if s.val < 101 then 11792955587888538441426277664555012 else 17669785093111808246323873475198984) else (if s.val < 103 then 14460093095126393259329757835689991 else 12448331153724009998551069864493062))))))) else (if s.val < 156 then (if s.val < 130 then (if s.val < 117 then (if s.val < 110 then (if s.val < 107 then (if s.val < 105 then 11228851006713920600330245250220037 else (if s.val < 106 then 10531643027890473652954696676016132 else 10209659719821896083027217612800003)) else (if s.val < 108 then 16877503297510590869994390158311432 else (if s.val < 109 then 13792041090988546411472066302705671 else 11869014715780661365699353595871238))) else (if s.val < 113 then (if s.val < 111 then 10710381814506493065042297120358405 else (if s.val < 112 then 10052471015170457064410422250045444 else 9753305423950619027627138443378691)) else (if s.val < 115 then (if s.val < 114 then 9781193768587714843201639739817986 else 47681418930104654125371778983264264) else (if s.val < 116 then 73442619055711535047373973878734856 else 49568950445357304882794570124886023)))) else (if s.val < 123 then (if s.val < 120 then (if s.val < 118 then 42522079460302014483579150365884423 else (if s.val < 119 then 36334675765958232011027001578094599 else 31075192491111497476446030569406471)) else (if s.val < 121 then 26974342082480047886040637132242951 else (if s.val < 122 then 14602070022798243627184738604679174 else 39861280921749764182914783954075656))) else (if s.val < 126 then (if s.val < 124 then 68079188303499879647411712087293960 else (if s.val < 125 then 40005792502637529630608253032333318 else 34281081363210800223145435349385222)) else (if s.val < 128 then (if s.val < 127 then 29367666768717306229037923230023686 else 25487387608046908436914247413268486) else (if s.val < 129 then 13203851108514973294990078764908549 else 33417811690102967253531167235768328))))) else (if s.val < 143 then (if s.val < 136 then (if s.val < 133 then (if s.val < 131 then 64575401309441994999860359523729416 else (if s.val < 132 then 32856241795994145936281586377949189 else 28205230924104938589164799295225861)) else (if s.val < 134 then 24489746372896289999667685197086725 else (if s.val < 135 then 12267057114264572676847668477034500 else 28363687754464735411605439328026632))) else (if s.val < 139 then (if s.val < 137 then 62306306209150617546645118867472392 else (if s.val < 138 then 27386328469525693172103525474238468 else 23792538397699625122822042574389252)) else (if s.val < 141 then (if s.val < 140 then 11609146314928541287900712522481667 else 24681162017312210433735426897346568) else (if s.val < 142 then 60971469763223543037109506980970504 else 23238574974178682340930479696379907)))) else (if s.val < 149 then (if s.val < 146 then (if s.val < 144 then 11078000605838486399922987039981570 else (if s.val < 145 then 22341078523302627239754723325116424 else 60556947836818928006741195464114184)) else (if s.val < 147 then 10534178393164002010083256505991169 else (if s.val < 148 then 9781193768587714843201639739817986 else 10534178393164002010083256505991169))) else (if s.val < 152 then (if s.val < 150 then 60556947836818928006741195464114184 else (if s.val < 151 then 50470250240935231194945528437669896 else 43224358152747624693018662919995400)) else (if s.val < 154 then (if s.val < 153 then 36462708674845244418780243407405064 else 30516158670707178685439707312029704) else (if s.val < 155 then 25704156150828314533743784673411080 else 22341078523302627239754723325116424)))))) else (if s.val < 182 then (if s.val < 169 then (if s.val < 162 then (if s.val < 159 then (if s.val < 157 then 44788639660756502433829841183703048 else (if s.val < 158 then 37774727562292925175387327978012680 else 32274390538003094905426456506007560)) else (if s.val < 160 then 28262275586762784024136073214951432 else (if s.val < 161 then 25704156150828314533743784673411080 else 9753305423950619027627138443378691))) else (if s.val < 165 then (if s.val < 163 then 10209659719821896083027217612800003 else (if s.val < 164 then 11078000605838486399922987039981570 else 23238574974178682340930479696379907)) else (if s.val < 167 then (if s.val < 166 then 60971469763223543037109506980970504 else 47090693240231411961880461277397000) else (if s.val < 168 then 39783953907516815946613079341531144 else 33401332019528977620449373307535368)))) else (if s.val < 175 then (if s.val < 172 then (if s.val < 170 then 28262275586762784024136073214951432 else (if s.val < 171 then 24681162017312210433735426897346568 else 44077487449168195268883899707555848)) else (if s.val < 173 then 37907830791900967356870312889155592 else (if s.val < 174 then 33401332019528977620449373307535368 else 30516158670707178685439707312029704))) else (if s.val < 178 then (if s.val < 176 then 10052471015170457064410422250045444 else (if s.val < 177 then 10531643027890473652954696676016132 else 11792955587888538441426277664555012)) else (if s.val < 180 then (if s.val < 179 then 11609146314928541287900712522481667 else 23792538397699625122822042574389252) else (if s.val < 181 then 27386328469525693172103525474238468 else 62306306209150617546645118867472392))))) else (if s.val < 195 then (if s.val < 188 then (if s.val < 185 then (if s.val < 183 then 44949631108064377489874760643903496 else (if s.val < 184 then 37907830791900967356870312889155592 else 32274390538003094905426456506007560)) else (if s.val < 186 then 28363687754464735411605439328026632 else (if s.val < 187 then 44949631108064377489874760643903496 else 39783953907516815946613079341531144))) else (if s.val < 191 then (if s.val < 189 then 36462708674845244418780243407405064 else (if s.val < 190 then 10710381814506493065042297120358405 else 11228851006713920600330245250220037)) else (if s.val < 193 then (if s.val < 192 then 12570025576287035511690670349746181 else 14717426059378239412986860678414341) else (if s.val < 194 then 12267057114264572676847668477034500 else 24489746372896289999667685197086725)))) else (if s.val < 201 then (if s.val < 198 then (if s.val < 196 then 28205230924104938589164799295225861 else (if s.val < 197 then 32856241795994145936281586377949189 else 64575401309441994999860359523729416)) else (if s.val < 199 then 44077487449168195268883899707555848 else (if s.val < 200 then 37774727562292925175387327978012680 else 33417811690102967253531167235768328))) else (if s.val < 204 then (if s.val < 202 then 47090693240231411961880461277397000 else (if s.val < 203 then 43224358152747624693018662919995400 else 11869014715780661365699353595871238)) else (if s.val < 206 then (if s.val < 205 then 12448331153724009998551069864493062 else 13912467865369195334440527944744966) else (if s.val < 207 then 16251283639869760134238499612131334 else 19449566661560481449059006873075718)))))))) else (if s.val < 312 then (if s.val < 260 then (if s.val < 234 then (if s.val < 221 then (if s.val < 214 then (if s.val < 211 then (if s.val < 209 then 13203851108514973294990078764908549 else (if s.val < 210 then 25487387608046908436914247413268486 else 29367666768717306229037923230023686)) else (if s.val < 212 then 34281081363210800223145435349385222 else (if s.val < 213 then 40005792502637529630608253032333318 else 68079188303499879647411712087293960))) else (if s.val < 217 then (if s.val < 215 then 44788639660756502433829841183703048 else (if s.val < 216 then 39861280921749764182914783954075656 else 50470250240935231194945528437669896)) else (if s.val < 219 then (if s.val < 218 then 13792041090988546411472066302705671 else 14460093095126393259329757835689991) else (if s.val < 220 then 16102968589760803254632663147872263 else 18718132267646688534660534233989127)))) else (if s.val < 227 then (if s.val < 224 then (if s.val < 222 then 22301781168520880215140863429312519 else (if s.val < 223 then 26831097570698933178627929564774407 else 14602070022798243627184738604679174)) else (if s.val < 225 then 26974342082480047886040637132242951 else (if s.val < 226 then 31075192491111497476446030569406471 else 36334675765958232011027001578094599))) else (if s.val < 230 then (if s.val < 228 then 42522079460302014483579150365884423 else (if s.val < 229 then 49568950445357304882794570124886023 else 73442619055711535047373973878734856)) else (if s.val < 232 then (if s.val < 231 then 47681418930104654125371778983264264 else 16877503297510590869994390158311432) else (if s.val < 233 then 12968067954219188289707118754267138 else 17669785093111808246323873475198984))))) else (if s.val < 247 then (if s.val < 240 then (if s.val < 237 then (if s.val < 235 then 16966238641262558420075813259968515 else (if s.val < 236 then 19562387821273187527971859058393096 else 22069800862058081012522180026564612)) else (if s.val < 238 then 22561649728951238458028575825068040 else (if s.val < 239 then 28623555657239108825102575083716613 else 26677712012485302675637979845754888))) else (if s.val < 243 then (if s.val < 241 then 37279075581603007072441456449814534 else (if s.val < 242 then 31904236407993902045573807093055496 else 49137949240070830642319949214777351)) else (if s.val < 245 then (if s.val < 244 then 38201925733571771676020116299972616 else 65931787691053619964907815015809032) else (if s.val < 246 then 56367362432606209173021133427965960 else 62801957624063037626510594894987272)))) else (if s.val < 253 then (if s.val < 250 then (if s.val < 248 then 53878963358977921453421685167357960 else (if s.val < 249 then 46086713684379791491238616998346760 else 39294640538879169978192387726376968)) else (if s.val < 251 then 33582605911499355421584395793858568 else (if s.val < 252 then 29190195806786961045194910046617608 else 16693693962895341175556094295015431))) else (if s.val < 256 then (if s.val < 254 then 52589762904063339837191239791280136 else (if s.val < 255 then 51078723036793786954852929182367752 else 51111681858103458566635479718952968)) else (if s.val < 258 then (if s.val < 257 then 52252567486560437177708394120740872 else 54335317676609864414791200917159944) else (if s.val < 259 then 57468950423392705582988699609595912 else 10534178393164002010083256505991169)))))) else (if s.val < 286 then (if s.val < 273 then (if s.val < 266 then (if s.val < 263 then (if s.val < 261 then 41255696207233591083025760531775495 else (if s.val < 262 then 35475208474037832852404135240138759 else 29953321510436749608029312559087623)) else (if s.val < 264 then 25006948017262288888699615685115911 else (if s.val < 265 then 20944127144771579239168283023245319 else 18070362743230219717921693353639943))) else (if s.val < 269 then (if s.val < 267 then 8101556402919916806868571829305346 else (if s.val < 268 then 12118741910621941013657263003402242 else 31165195560417216281777020197666822)) else (if s.val < 271 then (if s.val < 270 then 26388687286358972600369845926625286 else 22046983244341350921534229536833542) else (if s.val < 272 then 18436713724383721294029917798793222 else 15854509018923306558767420439265286)))) else (if s.val < 279 then (if s.val < 276 then (if s.val < 274 then 8310718777345024940478770335186947 else (if s.val < 275 then 7177438932805707682484546892201986 else 14747849702797916989687412703625219)) else (if s.val < 277 then 23872400328694487747398948593074181 else (if s.val < 278 then 19993388841593919133652663308124165 else 16729188001989530046621810459410437))) else (if s.val < 282 then (if s.val < 280 then 14367554544490167109641030720290821 else (if s.val < 281 then 8863414549056812520431603216809988 else 7657878599752739182650640448880643)) else (if s.val < 284 then (if s.val < 283 then 6883343934315382923925841214701570 else 18568549274377264846788814336688132) else (if s.val < 285 then 18568549274377264846788814336688132 else 15566752157377162406748686524612612))))) else (if s.val < 299 then (if s.val < 292 then (if s.val < 289 then (if s.val < 287 then 13369913309339548672394468504109060 else (if s.val < 288 then 9872464640818408536059957186920453 else 8566784267499926667742073024675844)) else (if s.val < 290 then 7727599403317036497790277641043971 else (if s.val < 291 then 7177438932805707682484546892201986 else 23872400328694487747398948593074181))) else (if s.val < 295 then (if s.val < 293 then 14747849702797916989687412703625219 else (if s.val < 294 then 12672705334142883795548825881411587 else 11567313849956753348389987055304710)) else (if s.val < 297 then (if s.val < 296 then 10104444762315405151941295600566277 else 9160044871717194686768096616644612) else (if s.val < 298 then 8543966553069030703370006796697603 else 8101556402919916806868571829305346)))) else (if s.val < 305 then (if s.val < 302 then (if s.val < 300 then 31165195560417216281777020197666822 else (if s.val < 301 then 12118741910621941013657263003402242 else 14305439704973578574369215232344071)) else (if s.val < 303 then 12594111038032262168131510770597894 else (if s.val < 304 then 11474775322290139676898796906741765 else 10739537819415220208169715183386628))) else (if s.val < 308 then (if s.val < 306 then 10222336266927674690686948829298691 else (if s.val < 307 then 9781193768587714843201639739817986 else 41255696207233591083025760531775495)) else (if s.val < 310 then (if s.val < 309 then 89427696235156249258433345827635209 else 88875000511801509451051836896182281) else (if s.val < 311 then 88790067925212992081229831973371913 else 88995427349046336734559753068347401))))))) else (if s.val < 364 then (if s.val < 338 then (if s.val < 325 then (if s.val < 318 then (if s.val < 315 then (if s.val < 313 then 89627985078349342288454991922331657 else (if s.val < 314 then 91144095431962879829755896821448713 else 41255696207233591083025760531775495)) else (if s.val < 316 then 91144095431962879829755896821448713 else (if s.val < 317 then 9781193768587714843201639739817986 else 31165195560417216281777020197666822))) else (if s.val < 321 then (if s.val < 319 then 12118741910621941013657263003402242 else (if s.val < 320 then 89627985078349342288454991922331657 else 10222336266927674690686948829298691)) else (if s.val < 323 then (if s.val < 322 then 8101556402919916806868571829305346 else 23872400328694487747398948593074181) else (if s.val < 324 then 12672705334142883795548825881411587 else 14747849702797916989687412703625219)))) else (if s.val < 331 then (if s.val < 328 then (if s.val < 326 then 88995427349046336734559753068347401 else (if s.val < 327 then 10739537819415220208169715183386628 else 8543966553069030703370006796697603)) else (if s.val < 329 then 7177438932805707682484546892201986 else (if s.val < 330 then 18568549274377264846788814336688132 else 13369913309339548672394468504109060))) else (if s.val < 334 then (if s.val < 332 then 15566752157377162406748686524612612 else (if s.val < 333 then 18568549274377264846788814336688132 else 88790067925212992081229831973371913)) else (if s.val < 336 then (if s.val < 335 then 11474775322290139676898796906741765 else 9160044871717194686768096616644612) else (if s.val < 337 then 7727599403317036497790277641043971 else 6883343934315382923925841214701570))))) else (if s.val < 351 then (if s.val < 344 then (if s.val < 341 then (if s.val < 339 then 14747849702797916989687412703625219 else (if s.val < 340 then 14367554544490167109641030720290821 else 16729188001989530046621810459410437)) else (if s.val < 342 then 19993388841593919133652663308124165 else (if s.val < 343 then 23872400328694487747398948593074181 else 88875000511801509451051836896182281))) else (if s.val < 347 then (if s.val < 345 then 12594111038032262168131510770597894 else (if s.val < 346 then 10104444762315405151941295600566277 else 8566784267499926667742073024675844)) else (if s.val < 349 then (if s.val < 348 then 7657878599752739182650640448880643 else 7177438932805707682484546892201986) else (if s.val < 350 then 12118741910621941013657263003402242 else 15854509018923306558767420439265286)))) else (if s.val < 357 then (if s.val < 354 then (if s.val < 352 then 18436713724383721294029917798793222 else (if s.val < 353 then 22046983244341350921534229536833542 else 26388687286358972600369845926625286)) else (if s.val < 355 then 31165195560417216281777020197666822 else (if s.val < 356 then 89427696235156249258433345827635209 else 16693693962895341175556094295015431))) else (if s.val < 360 then (if s.val < 358 then 14305439704973578574369215232344071 else (if s.val < 359 then 11567313849956753348389987055304710 else 9872464640818408536059957186920453)) else (if s.val < 362 then (if s.val < 361 then 8863414549056812520431603216809988 else 8310718777345024940478770335186947) else (if s.val < 363 then 8101556402919916806868571829305346 else 10534178393164002010083256505991169)))))) else (if s.val < 390 then (if s.val < 377 then (if s.val < 370 then (if s.val < 367 then (if s.val < 365 then 57468950423392705582988699609595912 else (if s.val < 366 then 18070362743230219717921693353639943 else 54335317676609864414791200917159944)) else (if s.val < 368 then 20944127144771579239168283023245319 else (if s.val < 369 then 52252567486560437177708394120740872 else 25006948017262288888699615685115911))) else (if s.val < 373 then (if s.val < 371 then 51111681858103458566635479718952968 else (if s.val < 372 then 29953321510436749608029312559087623 else 51078723036793786954852929182367752)) else (if s.val < 375 then (if s.val < 374 then 35475208474037832852404135240138759 else 52589762904063339837191239791280136) else (if s.val < 376 then 41255696207233591083025760531775495 else 29190195806786961045194910046617608)))) else (if s.val < 383 then (if s.val < 380 then (if s.val < 378 then 33582605911499355421584395793858568 else (if s.val < 379 then 39294640538879169978192387726376968 else 46086713684379791491238616998346760)) else (if s.val < 381 then 53878963358977921453421685167357960 else (if s.val < 382 then 62801957624063037626510594894987272 else 56367362432606209173021133427965960))) else (if s.val < 386 then (if s.val < 384 then 58452647424569519536289673360965640 else (if s.val < 385 then 57163446614230589003092328269742088 else 57329508984304844843099152368795656)) else (if s.val < 388 then (if s.val < 387 then 58835478289068036855114238929141768 else 61898122811382343521768975624044552) else (if s.val < 389 then 67092956027719016466182733645742088 else 75411280887586502414259477699100680))))) else (if s.val < 403 then (if s.val < 396 then (if s.val < 393 then (if s.val < 391 then 78078417930596599233629817393905673 else (if s.val < 392 then 75150144495216942695581901851197449 else 74283071366186075792599591079116809)) else (if s.val < 394 then 75205921236474966475675143560495113 else (if s.val < 395 then 78202647880429291330948088185487369 else 84107365545323893564026091565219849))) else (if s.val < 399 then (if s.val < 397 then 84107365545323893564026091565219849 else (if s.val < 398 then 78202647880429291330948088185487369 else 75205921236474966475675143560495113)) else (if s.val < 401 then (if s.val < 400 then 74283071366186075792599591079116809 else 75150144495216942695581901851197449) else (if s.val < 402 then 78078417930596599233629817393905673 else 75411280887586502414259477699100680)))) else (if s.val < 410 then (if s.val < 406 then (if s.val < 404 then 67092956027719016466182733645742088 else (if s.val < 405 then 61898122811382343521768975624044552 else 58835478289068036855114238929141768)) else (if s.val < 408 then (if s.val < 407 then 57329508984304844843099152368795656 else 57163446614230589003092328269742088) else (if s.val < 409 then 58452647424569519536289673360965640 else 81665869887239151429420360016068617))) else (if s.val < 413 then (if s.val < 411 then 81665869887239151429420360016068617 else (if s.val < 412 then 81683617190279460092150336724140040 else 81683617190279460092150336724140040)) else (if s.val < 415 then (if s.val < 414 then 90957750751416926421223860335542281 else 90957750751416926421223860335542281) else (if s.val < 416 then 83947641391983000823834357039890441 else 83947641391983000823834357039890441)))))))))
private def w_8_1 (s : Fin 417) : ℕ := (wp_8 s >>> 0) &&& 1048575
private def w_8_2 (s : Fin 417) : ℕ := (wp_8 s >>> 20) &&& 1048575
private def w_8_3 (s : Fin 417) : ℕ := (wp_8 s >>> 40) &&& 1048575
private def w_8_4 (s : Fin 417) : ℕ := (wp_8 s >>> 60) &&& 1048575
private def w_8_5 (s : Fin 417) : ℕ := (wp_8 s >>> 80) &&& 1048575
private def w_8_6 (s : Fin 417) : ℕ := (wp_8 s >>> 100) &&& 1048575
private lemma init_8_ok : ∀ v : Fin 9, initO1 8 v.val = (init_8 v).map st_8 := by decide
private lemma step_8_ok_b : ∀ a : Fin 27, ∀ b : Fin 16, (if h : 16 * a.val + b.val < 417 then let s : Fin 417 := ⟨16 * a.val + b.val, h⟩; decide (∀ v : Fin 9, stepO1 8 (st_8 s) v.val = (nxt_8 s v).map st_8) else true) = true := by decide
private lemma step_8_ok : ∀ s : Fin 417, ∀ v : Fin 9, stepO1 8 (st_8 s) v.val = (nxt_8 s v).map st_8 := by
  intro s
  have h := step_8_ok_b ⟨s.val / 16, by omega⟩ ⟨s.val % 16, by omega⟩
  have hlt : 16 * (s.val / 16) + s.val % 16 < 417 := by omega
  rw [dif_pos hlt] at h
  have hse : (⟨16 * (s.val / 16) + s.val % 16, hlt⟩ : Fin 417) = s := by ext; dsimp; omega
  rw [hse] at h
  exact of_decide_eq_true h
private lemma w_8_1_ok_b : ∀ a : Fin 27, ∀ b : Fin 16, (if h : 16 * a.val + b.val < 417 then let s : Fin 417 := ⟨16 * a.val + b.val, h⟩; decide (w_8_1 s = ∑ v : Fin 9, if (nxt_8 s v).isSome then 1 else 0) else true) = true := by decide
private lemma w_8_1_ok : ∀ s : Fin 417, w_8_1 s = ∑ v : Fin 9, if (nxt_8 s v).isSome then 1 else 0 := by
  intro s
  have h := w_8_1_ok_b ⟨s.val / 16, by omega⟩ ⟨s.val % 16, by omega⟩
  have hlt : 16 * (s.val / 16) + s.val % 16 < 417 := by omega
  rw [dif_pos hlt] at h
  have hse : (⟨16 * (s.val / 16) + s.val % 16, hlt⟩ : Fin 417) = s := by ext; dsimp; omega
  rw [hse] at h
  exact of_decide_eq_true h
private lemma w_8_2_ok_b : ∀ a : Fin 27, ∀ b : Fin 16, (if h : 16 * a.val + b.val < 417 then let s : Fin 417 := ⟨16 * a.val + b.val, h⟩; decide (w_8_2 s = ∑ v : Fin 9, Option.elim (nxt_8 s v) 0 w_8_1) else true) = true := by decide
private lemma w_8_2_ok : ∀ s : Fin 417, w_8_2 s = ∑ v : Fin 9, Option.elim (nxt_8 s v) 0 w_8_1 := by
  intro s
  have h := w_8_2_ok_b ⟨s.val / 16, by omega⟩ ⟨s.val % 16, by omega⟩
  have hlt : 16 * (s.val / 16) + s.val % 16 < 417 := by omega
  rw [dif_pos hlt] at h
  have hse : (⟨16 * (s.val / 16) + s.val % 16, hlt⟩ : Fin 417) = s := by ext; dsimp; omega
  rw [hse] at h
  exact of_decide_eq_true h
private lemma w_8_3_ok_b : ∀ a : Fin 27, ∀ b : Fin 16, (if h : 16 * a.val + b.val < 417 then let s : Fin 417 := ⟨16 * a.val + b.val, h⟩; decide (w_8_3 s = ∑ v : Fin 9, Option.elim (nxt_8 s v) 0 w_8_2) else true) = true := by decide
private lemma w_8_3_ok : ∀ s : Fin 417, w_8_3 s = ∑ v : Fin 9, Option.elim (nxt_8 s v) 0 w_8_2 := by
  intro s
  have h := w_8_3_ok_b ⟨s.val / 16, by omega⟩ ⟨s.val % 16, by omega⟩
  have hlt : 16 * (s.val / 16) + s.val % 16 < 417 := by omega
  rw [dif_pos hlt] at h
  have hse : (⟨16 * (s.val / 16) + s.val % 16, hlt⟩ : Fin 417) = s := by ext; dsimp; omega
  rw [hse] at h
  exact of_decide_eq_true h
private lemma w_8_4_ok_b : ∀ a : Fin 27, ∀ b : Fin 16, (if h : 16 * a.val + b.val < 417 then let s : Fin 417 := ⟨16 * a.val + b.val, h⟩; decide (w_8_4 s = ∑ v : Fin 9, Option.elim (nxt_8 s v) 0 w_8_3) else true) = true := by decide
private lemma w_8_4_ok : ∀ s : Fin 417, w_8_4 s = ∑ v : Fin 9, Option.elim (nxt_8 s v) 0 w_8_3 := by
  intro s
  have h := w_8_4_ok_b ⟨s.val / 16, by omega⟩ ⟨s.val % 16, by omega⟩
  have hlt : 16 * (s.val / 16) + s.val % 16 < 417 := by omega
  rw [dif_pos hlt] at h
  have hse : (⟨16 * (s.val / 16) + s.val % 16, hlt⟩ : Fin 417) = s := by ext; dsimp; omega
  rw [hse] at h
  exact of_decide_eq_true h
private lemma w_8_5_ok_b : ∀ a : Fin 27, ∀ b : Fin 16, (if h : 16 * a.val + b.val < 417 then let s : Fin 417 := ⟨16 * a.val + b.val, h⟩; decide (w_8_5 s = ∑ v : Fin 9, Option.elim (nxt_8 s v) 0 w_8_4) else true) = true := by decide
private lemma w_8_5_ok : ∀ s : Fin 417, w_8_5 s = ∑ v : Fin 9, Option.elim (nxt_8 s v) 0 w_8_4 := by
  intro s
  have h := w_8_5_ok_b ⟨s.val / 16, by omega⟩ ⟨s.val % 16, by omega⟩
  have hlt : 16 * (s.val / 16) + s.val % 16 < 417 := by omega
  rw [dif_pos hlt] at h
  have hse : (⟨16 * (s.val / 16) + s.val % 16, hlt⟩ : Fin 417) = s := by ext; dsimp; omega
  rw [hse] at h
  exact of_decide_eq_true h
private lemma w_8_6_ok_b : ∀ a : Fin 27, ∀ b : Fin 16, (if h : 16 * a.val + b.val < 417 then let s : Fin 417 := ⟨16 * a.val + b.val, h⟩; decide (w_8_6 s = ∑ v : Fin 9, Option.elim (nxt_8 s v) 0 w_8_5) else true) = true := by decide
private lemma w_8_6_ok : ∀ s : Fin 417, w_8_6 s = ∑ v : Fin 9, Option.elim (nxt_8 s v) 0 w_8_5 := by
  intro s
  have h := w_8_6_ok_b ⟨s.val / 16, by omega⟩ ⟨s.val % 16, by omega⟩
  have hlt : 16 * (s.val / 16) + s.val % 16 < 417 := by omega
  rw [dif_pos hlt] at h
  have hse : (⟨16 * (s.val / 16) + s.val % 16, hlt⟩ : Fin 417) = s := by ext; dsimp; omega
  rw [hse] at h
  exact of_decide_eq_true h
private lemma a_8_val : a 8 = 597477 := by
  have htot : (∑ v : Fin 9, Option.elim (init_8 v) 0 w_8_6) = 597477 := by decide
  rw [← htot]
  exact a_eq_dfa_sum 8 417 st_8 init_8 nxt_8 w_8_1 w_8_2 w_8_3 w_8_4 w_8_5 w_8_6 init_8_ok step_8_ok w_8_1_ok w_8_2_ok w_8_3_ok w_8_4_ok w_8_5_ok w_8_6_ok

/-!
## Part 4: Deduce exact polynomial, generating function, and 8th-order recurrence
-/

private lemma a_zero_val : a 0 = 0 := by decide

private lemma choose_cast (m : ℕ) :
    (Nat.choose m 0 : ℚ) = 1 ∧
    (Nat.choose m 1 : ℚ) = (m : ℚ) ∧
    (Nat.choose m 2 : ℚ) = (m : ℚ) * ((m : ℚ) - 1) / 2 ∧
    (Nat.choose m 3 : ℚ) = (m : ℚ) * ((m : ℚ) - 1) * ((m : ℚ) - 2) / 6 ∧
    (Nat.choose m 4 : ℚ) = (m : ℚ) * ((m : ℚ) - 1) * ((m : ℚ) - 2) * ((m : ℚ) - 3) / 24 ∧
    (Nat.choose m 5 : ℚ) = (m : ℚ) * ((m : ℚ) - 1) * ((m : ℚ) - 2) * ((m : ℚ) - 3) * ((m : ℚ) - 4) / 120 ∧
    (Nat.choose m 6 : ℚ) = (m : ℚ) * ((m : ℚ) - 1) * ((m : ℚ) - 2) * ((m : ℚ) - 3) * ((m : ℚ) - 4) * ((m : ℚ) - 5) / 720 ∧
    (Nat.choose m 7 : ℚ) = (m : ℚ) * ((m : ℚ) - 1) * ((m : ℚ) - 2) * ((m : ℚ) - 3) * ((m : ℚ) - 4) * ((m : ℚ) - 5) * ((m : ℚ) - 6) / 5040 := by
  have hrec : ∀ k : ℕ, (Nat.choose m k : ℚ) * (k.factorial : ℚ) = (Nat.descFactorial m k : ℚ) := by
    intro k
    have hnat : Nat.choose m k * k.factorial = Nat.descFactorial m k := by
      rw [mul_comm]; exact (Nat.descFactorial_eq_factorial_mul_choose m k).symm
    exact_mod_cast hnat
  have hd : ∀ k : ℕ, (Nat.descFactorial m k : ℚ) = ∏ i ∈ Finset.range k, ((m : ℚ) - (i : ℚ)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.descFactorial_succ, Finset.prod_range_succ, ← ih]
      by_cases hkm : k ≤ m
      · rw [Nat.cast_mul, Nat.cast_sub hkm]; ring
      · have h0 : Nat.descFactorial m k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
        have h1 : m - k = 0 := by omega
        rw [h0, h1]; simp
  refine ⟨by simp, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hrec 2; rw [hd 2] at h; simp [Finset.prod_range_succ, Nat.factorial] at h; linarith
  · have h := hrec 3; rw [hd 3] at h; simp [Finset.prod_range_succ, Nat.factorial] at h; linarith
  · have h := hrec 4; rw [hd 4] at h; simp [Finset.prod_range_succ, Nat.factorial] at h; linarith
  · have h := hrec 5; rw [hd 5] at h; simp [Finset.prod_range_succ, Nat.factorial] at h; linarith
  · have h := hrec 6; rw [hd 6] at h; simp [Finset.prod_range_succ, Nat.factorial] at h; linarith
  · have h := hrec 7; rw [hd 7] at h; simp [Finset.prod_range_succ, Nat.factorial] at h; linarith

private lemma a_poly_formula : ∀ n : ℕ, 1 ≤ n →
    (a n : ℚ) =
      (5 / 126 : ℚ) * (n : ℚ) ^ 7 + (233 / 180 : ℚ) * (n : ℚ) ^ 6 +
        (1073 / 180 : ℚ) * (n : ℚ) ^ 5 - (85 / 18 : ℚ) * (n : ℚ) ^ 4 -
        (89 / 36 : ℚ) * (n : ℚ) ^ 3 + (617 / 180 : ℚ) * (n : ℚ) ^ 2 -
        (177 / 70 : ℚ) * (n : ℚ) + 1 := by
  obtain ⟨C, hC⟩ := a_binomial_expansion
  have h1 := hC 1 (by omega); rw [a_1_val] at h1
  have h2 := hC 2 (by omega); rw [a_2_val] at h2
  have h3 := hC 3 (by omega); rw [a_3_val] at h3
  have h4 := hC 4 (by omega); rw [a_4_val] at h4
  have h5 := hC 5 (by omega); rw [a_5_val] at h5
  have h6 := hC 6 (by omega); rw [a_6_val] at h6
  have h7 := hC 7 (by omega); rw [a_7_val] at h7
  have h8 := hC 8 (by omega); rw [a_8_val] at h8
  simp only [Fin.sum_univ_eight, Fin.val_zero, Fin.val_one, Fin.val_two] at h1 h2 h3 h4 h5 h6 h7 h8
  norm_num [Nat.choose] at h1 h2 h3 h4 h5 h6 h7 h8
  have hC0 : C 0 = 2 := by omega
  have hC1 : C 1 = 191 := by omega
  have hC2 : C 2 = 1670 := by omega
  have hC3 : C 3 = 5150 := by omega
  have hC4 : C 4 = 7382 := by omega
  have hC5 : C 5 = 5244 := by omega
  have hC6 : C 6 = 1732 := by omega
  have hC7 : C 7 = 200 := by omega
  intro n hn
  have hCn := hC n hn
  simp only [Fin.sum_univ_eight, Fin.val_zero, Fin.val_one, Fin.val_two,
    hC0, hC1, hC2, hC3, hC4, hC5, hC6, hC7] at hCn
  have hq : (a n : ℚ) =
      2 * (Nat.choose (n - 1) 0 : ℚ) + 191 * (Nat.choose (n - 1) 1 : ℚ) +
      1670 * (Nat.choose (n - 1) 2 : ℚ) + 5150 * (Nat.choose (n - 1) 3 : ℚ) +
      7382 * (Nat.choose (n - 1) 4 : ℚ) + 5244 * (Nat.choose (n - 1) 5 : ℚ) +
      1732 * (Nat.choose (n - 1) 6 : ℚ) + 200 * (Nat.choose (n - 1) 7 : ℚ) := by
    exact_mod_cast hCn
  rw [hq]
  have hc := choose_cast (n - 1)
  rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2]
  have hsub : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by rw [Nat.cast_sub hn]; simp
  rw [hsub]
  ring

private lemma a_recurrence : ∀ n : ℕ, 8 < n →
    (a n : ℤ) =
      8 * a (n - 1) - 28 * a (n - 2) + 56 * a (n - 3) - 70 * a (n - 4) +
        56 * a (n - 5) - 28 * a (n - 6) + 8 * a (n - 7) - a (n - 8) := by
  intro n hn
  have hq : ((a n : ℤ) : ℚ) =
      8 * ((a (n - 1) : ℤ) : ℚ) - 28 * ((a (n - 2) : ℤ) : ℚ) + 56 * ((a (n - 3) : ℤ) : ℚ) -
      70 * ((a (n - 4) : ℤ) : ℚ) + 56 * ((a (n - 5) : ℤ) : ℚ) - 28 * ((a (n - 6) : ℤ) : ℚ) +
      8 * ((a (n - 7) : ℤ) : ℚ) - ((a (n - 8) : ℤ) : ℚ) := by
    simp only [Int.cast_natCast]
    rw [a_poly_formula n (by omega), a_poly_formula (n - 1) (by omega),
        a_poly_formula (n - 2) (by omega), a_poly_formula (n - 3) (by omega),
        a_poly_formula (n - 4) (by omega), a_poly_formula (n - 5) (by omega),
        a_poly_formula (n - 6) (by omega), a_poly_formula (n - 7) (by omega),
        a_poly_formula (n - 8) (by omega)]
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n),
        Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_sub (by omega : 4 ≤ n),
        Nat.cast_sub (by omega : 5 ≤ n), Nat.cast_sub (by omega : 6 ≤ n),
        Nat.cast_sub (by omega : 7 ≤ n), Nat.cast_sub (by omega : 8 ≤ n)]
    push_cast
    ring
  exact_mod_cast hq

private lemma a_gf :
    (1 - PowerSeries.X) ^ 8 * PowerSeries.mk (fun n => (a n : ℤ)) =
      PowerSeries.X *
        (2 + 177 * PowerSeries.X + 566 * PowerSeries.X ^ 2 - 405 * PowerSeries.X ^ 3 -
          268 * PowerSeries.X ^ 4 + 121 * PowerSeries.X ^ 5 + 8 * PowerSeries.X ^ 6 -
          PowerSeries.X ^ 7) := by
  have h18 : (1 - (PowerSeries.X : PowerSeries ℤ)) ^ 8 =
      1 - 8 * PowerSeries.X + 28 * PowerSeries.X ^ 2 - 56 * PowerSeries.X ^ 3 +
      70 * PowerSeries.X ^ 4 - 56 * PowerSeries.X ^ 5 + 28 * PowerSeries.X ^ 6 -
      8 * PowerSeries.X ^ 7 + PowerSeries.X ^ 8 := by ring
  rw [h18]
  ext n
  have hmul : ∀ (k : ℕ) (c : ℤ),
      (PowerSeries.coeff n) (PowerSeries.C c * PowerSeries.X ^ k * PowerSeries.mk (fun m => (a m : ℤ))) =
      if k ≤ n then c * (a (n - k) : ℤ) else 0 := by
    intro k c
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    split_ifs <;> simp
  have hmul1 : ∀ (k : ℕ),
      (PowerSeries.coeff n) (PowerSeries.X ^ k * PowerSeries.mk (fun m => (a m : ℤ))) =
      if k ≤ n then (a (n - k) : ℤ) else 0 := by
    intro k; rw [PowerSeries.coeff_X_pow_mul']; split_ifs <;> simp
  -- Expand LHS and RHS directly via coeff rules
  have hL :
      (PowerSeries.coeff n)
        ((1 - 8 * PowerSeries.X + 28 * PowerSeries.X ^ 2 - 56 * PowerSeries.X ^ 3 +
          70 * PowerSeries.X ^ 4 - 56 * PowerSeries.X ^ 5 + 28 * PowerSeries.X ^ 6 -
          8 * PowerSeries.X ^ 7 + PowerSeries.X ^ 8) * PowerSeries.mk (fun m => (a m : ℤ))) =
      (a n : ℤ) -
      (if 1 ≤ n then 8 * (a (n - 1) : ℤ) else 0) +
      (if 2 ≤ n then 28 * (a (n - 2) : ℤ) else 0) -
      (if 3 ≤ n then 56 * (a (n - 3) : ℤ) else 0) +
      (if 4 ≤ n then 70 * (a (n - 4) : ℤ) else 0) -
      (if 5 ≤ n then 56 * (a (n - 5) : ℤ) else 0) +
      (if 6 ≤ n then 28 * (a (n - 6) : ℤ) else 0) -
      (if 7 ≤ n then 8 * (a (n - 7) : ℤ) else 0) +
      (if 8 ≤ n then (a (n - 8) : ℤ) else 0) := by
    simp only [add_mul, sub_mul, one_mul, map_add, map_sub]
    have hc1 : (8 : PowerSeries ℤ) = PowerSeries.C 8 := rfl
    have hc2 : (28 : PowerSeries ℤ) = PowerSeries.C 28 := rfl
    have hc3 : (56 : PowerSeries ℤ) = PowerSeries.C 56 := rfl
    have hc4 : (70 : PowerSeries ℤ) = PowerSeries.C 70 := rfl
    have hx1 : (PowerSeries.X : PowerSeries ℤ) = PowerSeries.X ^ 1 := (pow_one _).symm
    rw [hc1, hc2, hc3, hc4]
    nth_rw 1 [hx1]
    rw [hmul 1 8, hmul 2 28, hmul 3 56, hmul 4 70, hmul 5 56, hmul 6 28, hmul 7 8, hmul1 8]
    simp
  rw [hL]
  have hre : PowerSeries.X *
      (2 + 177 * PowerSeries.X + 566 * PowerSeries.X ^ 2 - 405 * PowerSeries.X ^ 3 -
        268 * PowerSeries.X ^ 4 + 121 * PowerSeries.X ^ 5 + 8 * PowerSeries.X ^ 6 -
        PowerSeries.X ^ 7 : PowerSeries ℤ) =
      PowerSeries.C 2 * PowerSeries.X ^ 1 + PowerSeries.C 177 * PowerSeries.X ^ 2 +
      PowerSeries.C 566 * PowerSeries.X ^ 3 - PowerSeries.C 405 * PowerSeries.X ^ 4 -
      PowerSeries.C 268 * PowerSeries.X ^ 5 + PowerSeries.C 121 * PowerSeries.X ^ 6 +
      PowerSeries.C 8 * PowerSeries.X ^ 7 - PowerSeries.X ^ 8 := by
    simp only [map_ofNat]; ring
  rw [hre]
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  by_cases hn8 : 8 < n
  · have hrec := a_recurrence n hn8
    have hne : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 4 ∧ n ≠ 5 ∧ n ≠ 6 ∧ n ≠ 7 ∧ n ≠ 8 := by omega
    have hge : 1 ≤ n ∧ 2 ≤ n ∧ 3 ≤ n ∧ 4 ≤ n ∧ 5 ≤ n ∧ 6 ≤ n ∧ 7 ≤ n ∧ 8 ≤ n := by omega
    simp only [hne, hge, ↓reduceIte, mul_zero, add_zero, sub_zero]
    omega
  · have hnle : n ≤ 8 := by omega
    interval_cases n <;> simp [a_zero_val, a_1_val, a_2_val, a_3_val, a_4_val, a_5_val, a_6_val, a_7_val, a_8_val]

private lemma proof_main : type_of% @OMA.S_oeis_a229017.main :=
  ⟨a_poly_formula, a_gf, a_recurrence⟩

end OMA.P_oeis_a229017

theorem OMA.solution : type_of% @OMA.S_oeis_a229017.main :=
  OMA.P_oeis_a229017.proof_main
