import OMAStatements.S_mo_484748
import Mathlib

/-!
Credit: the Brunn-Minkowski part (namespace OMA.P_mo_484748_BM, everything up to and
including compact_brunn_minkowski_euclidean) is adapted from the merged proof file
proofs/Erdos533.erdos_533.variants.lrss_lower.lean of this repository (author in the git
history: Austin S. Lin). The rest of this file (reduction of the weighted bound to the
planar isodiametric inequality, and the isodiametric inequality from Brunn-Minkowski)
was written by a Claude Opus worker of this account.
-/

namespace OMA.P_mo_484748_BM

open Filter SimpleGraph Set MeasureTheory
open scoped ENNReal NNReal Pointwise Topology BigOperators RealInnerProductSpace

structure OpenBox (h : ℕ) where
  lo : Fin h → ℝ
  hi : Fin h → ℝ
  lt : ∀ i, lo i < hi i

namespace OpenBox

variable {h : ℕ}

def toSet (B : OpenBox h) : Set (Fin h → ℝ) :=
  Set.univ.pi fun i => Set.Ioo (B.lo i) (B.hi i)

def vol (B : OpenBox h) : ℝ :=
  ∏ i : Fin h, (B.hi i - B.lo i)

lemma vol_pos (B : OpenBox h) : 0 < B.vol :=
  Finset.prod_pos fun i _ => sub_pos.mpr (B.lt i)

lemma vol_nonneg (B : OpenBox h) : 0 ≤ B.vol :=
  B.vol_pos.le

lemma isOpen_toSet (B : OpenBox h) : IsOpen B.toSet :=
  isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo

lemma volume_toSet (B : OpenBox h) : volume B.toSet = ENNReal.ofReal B.vol := by
  rw [toSet, MeasureTheory.volume_pi, Measure.pi_pi]
  simp only [Real.volume_Ioo]
  rw [vol, ENNReal.ofReal_prod_of_nonneg fun i _ => sub_nonneg.mpr (B.lt i).le]

def add (A B : OpenBox h) : OpenBox h where
  lo := fun i => A.lo i + B.lo i
  hi := fun i => A.hi i + B.hi i
  lt := fun i => add_lt_add (A.lt i) (B.lt i)

lemma add_toSet_subset (A B : OpenBox h) : (A.add B).toSet ⊆ A.toSet + B.toSet := by
  intro x hx
  have hcoord : ∀ i : Fin h,
      ∃ u v : ℝ, u ∈ Set.Ioo (A.lo i) (A.hi i) ∧ v ∈ Set.Ioo (B.lo i) (B.hi i) ∧ u + v = x i := by
    intro i
    have hxi := hx i (Set.mem_univ i)
    simp only [add, Set.mem_Ioo] at hxi
    set da := A.hi i - A.lo i
    set db := B.hi i - B.lo i
    have hda : 0 < da := sub_pos.mpr (A.lt i)
    have hdb : 0 < db := sub_pos.mpr (B.lt i)
    have hdab : 0 < da + db := add_pos hda hdb
    set t := (x i - A.lo i - B.lo i) / (da + db)
    have ht0 : 0 < t := div_pos (by linarith) hdab
    have ht1 : t < 1 := (div_lt_one hdab).mpr (by linarith)
    refine ⟨A.lo i + t * da, B.lo i + t * db, ?_, ?_, ?_⟩
    · constructor <;> nlinarith
    · constructor <;> nlinarith
    · have : t * (da + db) = x i - A.lo i - B.lo i := div_mul_cancel₀ _ hdab.ne'
      linarith
  choose u v hu hv huv using hcoord
  refine ⟨u, fun i _ => hu i, v, fun i _ => hv i, ?_⟩
  ext i
  exact huv i

lemma vol_add_ge (A B : OpenBox h) :
    (2 : ℝ) ^ h * Real.sqrt (A.vol * B.vol) ≤ (A.add B).vol := by
  have h1 : ∀ i : Fin h,
      2 * Real.sqrt ((A.hi i - A.lo i) * (B.hi i - B.lo i)) ≤
        (A.hi i + B.hi i) - (A.lo i + B.lo i) := by
    intro i
    have ha : 0 ≤ A.hi i - A.lo i := sub_nonneg.mpr (A.lt i).le
    have hb : 0 ≤ B.hi i - B.lo i := sub_nonneg.mpr (B.lt i).le
    have hsq : 0 ≤ (Real.sqrt (A.hi i - A.lo i) - Real.sqrt (B.hi i - B.lo i)) ^ 2 := sq_nonneg _
    rw [Real.sqrt_mul ha]
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
  have hprod :
      ∏ i : Fin h, (2 * Real.sqrt ((A.hi i - A.lo i) * (B.hi i - B.lo i))) ≤
        ∏ i : Fin h, ((A.hi i + B.hi i) - (A.lo i + B.lo i)) :=
    Finset.prod_le_prod (fun i _ => by positivity) (fun i _ => h1 i)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
  have hsqrt :
      ∏ i : Fin h, Real.sqrt ((A.hi i - A.lo i) * (B.hi i - B.lo i)) =
        Real.sqrt (A.vol * B.vol) := by
    rw [← Real.sqrt_prod _ (fun i _ => mul_nonneg (sub_nonneg.mpr (A.lt i).le) (sub_nonneg.mpr (B.lt i).le))]
    simp only [vol, Finset.prod_mul_distrib]
  rw [hsqrt] at hprod
  exact hprod

noncomputable def cutLeft (B : OpenBox h) (j : Fin h) (c : ℝ) : Option (OpenBox h) := by
  classical
  exact if hc : B.lo j < c then
    some ⟨B.lo, Function.update B.hi j (min (B.hi j) c), fun i => by
      by_cases hij : i = j
      · subst hij; simp [lt_min (B.lt i) hc]
      · simp [hij, B.lt i]⟩
  else none

noncomputable def cutRight (B : OpenBox h) (j : Fin h) (c : ℝ) : Option (OpenBox h) := by
  classical
  exact if hc : c < B.hi j then
    some ⟨Function.update B.lo j (max (B.lo j) c), B.hi, fun i => by
      by_cases hij : i = j
      · subst hij; simp [max_lt (B.lt i) hc]
      · simp [hij, B.lt i]⟩
  else none

lemma cutLeft_subset {B B' : OpenBox h} {j : Fin h} {c : ℝ}
    (hB' : B.cutLeft j c = some B') :
    B'.toSet ⊆ B.toSet ∧ ∀ x ∈ B'.toSet, x j < c := by
  classical
  simp only [cutLeft] at hB'
  split_ifs at hB' with hc
  cases hB'
  refine ⟨fun x hx i _ => ?_, fun x hx => ?_⟩
  · have hxi := hx i (Set.mem_univ i)
    by_cases hij : i = j
    · subst hij
      simp only [Function.update_self, Set.mem_Ioo] at hxi
      exact ⟨hxi.1, lt_of_lt_of_le hxi.2 (min_le_left _ _)⟩
    · simpa [Function.update_of_ne hij] using hxi
  · have hxj := hx j (Set.mem_univ j)
    simp only [Function.update_self, Set.mem_Ioo] at hxj
    exact lt_of_lt_of_le hxj.2 (min_le_right _ _)

lemma cutRight_subset {B B' : OpenBox h} {j : Fin h} {c : ℝ}
    (hB' : B.cutRight j c = some B') :
    B'.toSet ⊆ B.toSet ∧ ∀ x ∈ B'.toSet, c < x j := by
  classical
  simp only [cutRight] at hB'
  split_ifs at hB' with hc
  cases hB'
  refine ⟨fun x hx i _ => ?_, fun x hx => ?_⟩
  · have hxi := hx i (Set.mem_univ i)
    by_cases hij : i = j
    · subst hij
      simp only [Function.update_self, Set.mem_Ioo] at hxi
      exact ⟨lt_of_le_of_lt (le_max_left _ _) hxi.1, hxi.2⟩
    · simpa [Function.update_of_ne hij] using hxi
  · have hxj := hx j (Set.mem_univ j)
    simp only [Function.update_self, Set.mem_Ioo] at hxj
    exact lt_of_le_of_lt (le_max_right _ _) hxj.1

def restVol (B : OpenBox h) (j : Fin h) : ℝ :=
  ∏ i ∈ Finset.univ.erase j, (B.hi i - B.lo i)

lemma vol_eq_mul_restVol (B : OpenBox h) (j : Fin h) :
    B.vol = (B.hi j - B.lo j) * B.restVol j := by
  rw [vol, restVol, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]

def leftVolFn (B : OpenBox h) (j : Fin h) (c : ℝ) : ℝ :=
  max 0 (min (B.hi j) c - B.lo j) * B.restVol j

def rightVolFn (B : OpenBox h) (j : Fin h) (c : ℝ) : ℝ :=
  max 0 (B.hi j - max (B.lo j) c) * B.restVol j

lemma leftVolFn_eq_opt (B : OpenBox h) (j : Fin h) (c : ℝ) :
    (match B.cutLeft j c with | some B' => B'.vol | none => 0) = B.leftVolFn j c := by
  classical
  simp only [cutLeft, leftVolFn]
  split_ifs with hc
  · dsimp only
    rw [vol_eq_mul_restVol _ j]
    simp only [restVol, Function.update_self]
    have hrest : ∏ i ∈ Finset.univ.erase j, (Function.update B.hi j (min (B.hi j) c) i - B.lo i) =
        ∏ i ∈ Finset.univ.erase j, (B.hi i - B.lo i) := by
      apply Finset.prod_congr rfl
      intro i hi
      simp [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hrest]
    have hpos : 0 ≤ min (B.hi j) c - B.lo j := by
      have := lt_min (B.lt j) hc; linarith
    rw [max_eq_right hpos]
  · dsimp only
    have hle : min (B.hi j) c - B.lo j ≤ 0 := by
      have : c ≤ B.lo j := not_lt.mp hc
      exact sub_nonpos.mpr (le_trans (min_le_right _ _) this)
    rw [max_eq_left hle, zero_mul]

lemma rightVolFn_eq_opt (B : OpenBox h) (j : Fin h) (c : ℝ) :
    (match B.cutRight j c with | some B' => B'.vol | none => 0) = B.rightVolFn j c := by
  classical
  simp only [cutRight, rightVolFn]
  split_ifs with hc
  · dsimp only
    rw [vol_eq_mul_restVol _ j]
    simp only [restVol, Function.update_self]
    have hrest : ∏ i ∈ Finset.univ.erase j, (B.hi i - Function.update B.lo j (max (B.lo j) c) i) =
        ∏ i ∈ Finset.univ.erase j, (B.hi i - B.lo i) := by
      apply Finset.prod_congr rfl
      intro i hi
      simp [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hrest]
    have hpos : 0 ≤ B.hi j - max (B.lo j) c := by
      have := max_lt (B.lt j) hc; linarith
    rw [max_eq_right hpos]
  · dsimp only
    have hle : B.hi j - max (B.lo j) c ≤ 0 := by
      have : B.hi j ≤ c := not_lt.mp hc
      exact sub_nonpos.mpr (le_trans this (le_max_right _ _))
    rw [max_eq_left hle, zero_mul]

lemma leftVolFn_add_rightVolFn (B : OpenBox h) (j : Fin h) (c : ℝ) :
    B.leftVolFn j c + B.rightVolFn j c = B.vol := by
  rw [leftVolFn, rightVolFn, vol_eq_mul_restVol B j, ← add_mul]
  congr 1
  have hlt := B.lt j
  rcases le_total c (B.lo j) with h1 | h1
  · rw [min_eq_right (le_trans h1 hlt.le), max_eq_left (by linarith),
        max_eq_left h1, max_eq_right (by linarith)]
    ring
  · rcases le_total c (B.hi j) with h2 | h2
    · rw [min_eq_right h2, max_eq_right h1,
          max_eq_right (by linarith), max_eq_right (by linarith)]
      ring
    · rw [min_eq_left h2, max_eq_right (by linarith),
          max_eq_right (le_trans hlt.le h2), max_eq_left (by linarith)]
      ring

lemma continuous_leftVolFn (B : OpenBox h) (j : Fin h) :
    Continuous (B.leftVolFn j) := by
  unfold leftVolFn
  exact ((continuous_const.max ((continuous_const.min continuous_id).sub continuous_const)).mul
    continuous_const)

lemma disjoint_sep {A B : OpenBox h} (hdisj : Disjoint A.toSet B.toSet) :
    ∃ j : Fin h, A.hi j ≤ B.lo j ∨ B.hi j ≤ A.lo j := by
  by_contra hall
  push Not at hall
  let x : Fin h → ℝ := fun i => (max (A.lo i) (B.lo i) + min (A.hi i) (B.hi i)) / 2
  have hlt : ∀ i, max (A.lo i) (B.lo i) < min (A.hi i) (B.hi i) := fun i =>
    max_lt (lt_min (A.lt i) (hall i).2) (lt_min (hall i).1 (B.lt i))
  have hxA : x ∈ A.toSet := fun i _ => by
    have := hlt i
    dsimp only [x]
    constructor
    · linarith [le_max_left (A.lo i) (B.lo i)]
    · linarith [min_le_left (A.hi i) (B.hi i)]
  have hxB : x ∈ B.toSet := fun i _ => by
    have := hlt i
    dsimp only [x]
    constructor
    · linarith [le_max_right (A.lo i) (B.lo i)]
    · linarith [min_le_right (A.hi i) (B.hi i)]
  exact Set.disjoint_left.mp hdisj hxA hxB

end OpenBox

def boxUnion {h : ℕ} (S : List (OpenBox h)) : Set (Fin h → ℝ) :=
  ⋃ B ∈ S, B.toSet

def boxVolSum {h : ℕ} (S : List (OpenBox h)) : ℝ :=
  (S.map OpenBox.vol).sum

noncomputable def cutLeftList {h : ℕ} (S : List (OpenBox h)) (j : Fin h) (c : ℝ) : List (OpenBox h) :=
  S.filterMap fun B => B.cutLeft j c

noncomputable def cutRightList {h : ℕ} (S : List (OpenBox h)) (j : Fin h) (c : ℝ) : List (OpenBox h) :=
  S.filterMap fun B => B.cutRight j c

lemma isOpen_boxUnion {h : ℕ} (S : List (OpenBox h)) : IsOpen (boxUnion S) :=
  isOpen_biUnion fun B _ => B.isOpen_toSet

lemma boxVolSum_nonneg {h : ℕ} (S : List (OpenBox h)) : 0 ≤ boxVolSum S := by
  unfold boxVolSum
  exact List.sum_nonneg fun x hx => by
    rcases List.mem_map.mp hx with ⟨B, _, rfl⟩
    exact B.vol_nonneg

lemma boxVolSum_pos {h : ℕ} {S : List (OpenBox h)} (hS : S ≠ []) : 0 < boxVolSum S := by
  cases S with
  | nil => contradiction
  | cons B rest =>
    have hrest := boxVolSum_nonneg rest
    simp only [boxVolSum, List.map_cons, List.sum_cons] at hrest ⊢
    linarith [B.vol_pos]

lemma boxVolSum_cutLeft_eq {h : ℕ} (S : List (OpenBox h)) (j : Fin h) (c : ℝ) :
    boxVolSum (cutLeftList S j c) = (S.map fun B => B.leftVolFn j c).sum := by
  induction S with
  | nil => simp [boxVolSum, cutLeftList]
  | cons B rest ih =>
    simp only [boxVolSum, cutLeftList, List.filterMap_cons, List.map_cons, List.sum_cons] at ih ⊢
    have hB := B.leftVolFn_eq_opt j c
    cases hopt : B.cutLeft j c with
    | none =>
      rw [hopt] at hB
      simp only [← hB, zero_add]
      exact ih
    | some B' =>
      rw [hopt] at hB
      simp only [List.map_cons, List.sum_cons, ← hB]
      rw [ih]

lemma boxVolSum_cutRight_eq {h : ℕ} (S : List (OpenBox h)) (j : Fin h) (c : ℝ) :
    boxVolSum (cutRightList S j c) = (S.map fun B => B.rightVolFn j c).sum := by
  induction S with
  | nil => simp [boxVolSum, cutRightList]
  | cons B rest ih =>
    simp only [boxVolSum, cutRightList, List.filterMap_cons, List.map_cons, List.sum_cons] at ih ⊢
    have hB := B.rightVolFn_eq_opt j c
    cases hopt : B.cutRight j c with
    | none =>
      rw [hopt] at hB
      simp only [← hB, zero_add]
      exact ih
    | some B' =>
      rw [hopt] at hB
      simp only [List.map_cons, List.sum_cons, ← hB]
      rw [ih]

lemma boxVolSum_cut_add {h : ℕ} (S : List (OpenBox h)) (j : Fin h) (c : ℝ) :
    boxVolSum (cutLeftList S j c) + boxVolSum (cutRightList S j c) = boxVolSum S := by
  rw [boxVolSum_cutLeft_eq, boxVolSum_cutRight_eq]
  induction S with
  | nil => simp [boxVolSum]
  | cons B rest ih =>
    simp only [boxVolSum, List.map_cons, List.sum_cons] at ih ⊢
    linarith [B.leftVolFn_add_rightVolFn j c]

lemma cutLeftList_length_le {h : ℕ} (S : List (OpenBox h)) (j : Fin h) (c : ℝ) :
    (cutLeftList S j c).length ≤ S.length := by
  induction S with
  | nil => simp [cutLeftList]
  | cons B rest ih =>
    simp only [cutLeftList, List.filterMap_cons, List.length_cons] at ih ⊢
    cases B.cutLeft j c <;> simp <;> omega

lemma cutRightList_length_le {h : ℕ} (S : List (OpenBox h)) (j : Fin h) (c : ℝ) :
    (cutRightList S j c).length ≤ S.length := by
  induction S with
  | nil => simp [cutRightList]
  | cons B rest ih =>
    simp only [cutRightList, List.filterMap_cons, List.length_cons] at ih ⊢
    cases B.cutRight j c <;> simp <;> omega

lemma cutLeftList_length_lt {h : ℕ} {S : List (OpenBox h)} {B : OpenBox h} {j : Fin h} {c : ℝ}
    (hB : B ∈ S) (hc : c ≤ B.lo j) : (cutLeftList S j c).length < S.length := by
  induction S with
  | nil => cases hB
  | cons X rest ih =>
    simp only [cutLeftList, List.filterMap_cons, List.length_cons]
    rcases List.mem_cons.mp hB with rfl | hmem
    · have hnone : OpenBox.cutLeft B j c = none := by
        classical
        simp [OpenBox.cutLeft, not_lt.mpr hc]
      rw [hnone]
      dsimp only
      have hle : (List.filterMap (fun B => B.cutLeft j c) rest).length ≤ rest.length :=
        cutLeftList_length_le rest j c
      omega
    · have hlt : (List.filterMap (fun B => B.cutLeft j c) rest).length < rest.length := ih hmem
      cases OpenBox.cutLeft X j c
      · dsimp only; omega
      · dsimp only; simp only [List.length_cons]; omega

lemma cutRightList_length_lt {h : ℕ} {S : List (OpenBox h)} {B : OpenBox h} {j : Fin h} {c : ℝ}
    (hB : B ∈ S) (hc : B.hi j ≤ c) : (cutRightList S j c).length < S.length := by
  induction S with
  | nil => cases hB
  | cons X rest ih =>
    simp only [cutRightList, List.filterMap_cons, List.length_cons]
    rcases List.mem_cons.mp hB with rfl | hmem
    · have hnone : OpenBox.cutRight B j c = none := by
        classical
        simp [OpenBox.cutRight, not_lt.mpr hc]
      rw [hnone]
      dsimp only
      have hle : (List.filterMap (fun B => B.cutRight j c) rest).length ≤ rest.length :=
        cutRightList_length_le rest j c
      omega
    · have hlt : (List.filterMap (fun B => B.cutRight j c) rest).length < rest.length := ih hmem
      cases OpenBox.cutRight X j c
      · dsimp only; omega
      · dsimp only; simp only [List.length_cons]; omega

lemma cutLeftList_pairwise {h : ℕ} {S : List (OpenBox h)} (hP : S.Pairwise (fun A B => Disjoint A.toSet B.toSet))
    (j : Fin h) (c : ℝ) :
    (cutLeftList S j c).Pairwise (fun A B => Disjoint A.toSet B.toSet) := by
  induction S with
  | nil => simp [cutLeftList]
  | cons X rest ih =>
    rw [List.pairwise_cons] at hP
    simp only [cutLeftList, List.filterMap_cons]
    cases hopt : OpenBox.cutLeft X j c with
    | none => exact ih hP.2
    | some X' =>
      rw [List.pairwise_cons]
      refine ⟨fun Y' hY' => ?_, ih hP.2⟩
      rcases List.mem_filterMap.mp hY' with ⟨Y, hY, hYopt⟩
      exact (hP.1 Y hY).mono (OpenBox.cutLeft_subset hopt).1 (OpenBox.cutLeft_subset hYopt).1

lemma cutRightList_pairwise {h : ℕ} {S : List (OpenBox h)} (hP : S.Pairwise (fun A B => Disjoint A.toSet B.toSet))
    (j : Fin h) (c : ℝ) :
    (cutRightList S j c).Pairwise (fun A B => Disjoint A.toSet B.toSet) := by
  induction S with
  | nil => simp [cutRightList]
  | cons X rest ih =>
    rw [List.pairwise_cons] at hP
    simp only [cutRightList, List.filterMap_cons]
    cases hopt : OpenBox.cutRight X j c with
    | none => exact ih hP.2
    | some X' =>
      rw [List.pairwise_cons]
      refine ⟨fun Y' hY' => ?_, ih hP.2⟩
      rcases List.mem_filterMap.mp hY' with ⟨Y, hY, hYopt⟩
      exact (hP.1 Y hY).mono (OpenBox.cutRight_subset hopt).1 (OpenBox.cutRight_subset hYopt).1

lemma boxUnion_cutLeft_subset {h : ℕ} (S : List (OpenBox h)) (j : Fin h) (c : ℝ) :
    boxUnion (cutLeftList S j c) ⊆ boxUnion S ∧ ∀ x ∈ boxUnion (cutLeftList S j c), x j < c := by
  constructor
  · intro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨B', hB', hxB'⟩
    rcases List.mem_filterMap.mp hB' with ⟨B, hB, hopt⟩
    exact Set.mem_iUnion₂.mpr ⟨B, hB, (OpenBox.cutLeft_subset hopt).1 hxB'⟩
  · intro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨B', hB', hxB'⟩
    rcases List.mem_filterMap.mp hB' with ⟨B, _, hopt⟩
    exact (OpenBox.cutLeft_subset hopt).2 x hxB'

lemma boxUnion_cutRight_subset {h : ℕ} (S : List (OpenBox h)) (j : Fin h) (c : ℝ) :
    boxUnion (cutRightList S j c) ⊆ boxUnion S ∧ ∀ x ∈ boxUnion (cutRightList S j c), c < x j := by
  constructor
  · intro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨B', hB', hxB'⟩
    rcases List.mem_filterMap.mp hB' with ⟨B, hB, hopt⟩
    exact Set.mem_iUnion₂.mpr ⟨B, hB, (OpenBox.cutRight_subset hopt).1 hxB'⟩
  · intro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨B', hB', hxB'⟩
    rcases List.mem_filterMap.mp hB' with ⟨B, _, hopt⟩
    exact (OpenBox.cutRight_subset hopt).2 x hxB'

lemma exists_cut_vol {h : ℕ} (S : List (OpenBox h)) (j : Fin h) {v : ℝ}
    (hv0 : 0 ≤ v) (hv1 : v ≤ boxVolSum S) :
    ∃ c : ℝ, boxVolSum (cutLeftList S j c) = v := by
  let f : ℝ → ℝ := fun c => (S.map fun B => B.leftVolFn j c).sum
  have hf_eq : ∀ c, boxVolSum (cutLeftList S j c) = f c := fun c => boxVolSum_cutLeft_eq S j c
  have hf_cont : Continuous f := by
    have : ∀ L : List (OpenBox h), Continuous (fun c => (L.map fun B => B.leftVolFn j c).sum) := by
      intro L
      induction L with
      | nil => simp [continuous_const]
      | cons B rest ih =>
        simp only [List.map_cons, List.sum_cons]
        exact (B.continuous_leftVolFn j).add ih
    exact this S
  let lo0 : ℝ := S.foldl (fun acc B => min acc (B.lo j)) 0
  let hi0 : ℝ := S.foldl (fun acc B => max acc (B.hi j)) 0
  have hlo : ∀ B ∈ S, lo0 ≤ B.lo j := by
    have hfold : ∀ (L : List (OpenBox h)) (init : ℝ),
        (L.foldl (fun acc B => min acc (B.lo j)) init) ≤ init ∧
        ∀ B ∈ L, (L.foldl (fun acc B => min acc (B.lo j)) init) ≤ B.lo j := by
      intro L
      induction L with
      | nil => intro init; exact ⟨le_rfl, fun _ h => by cases h⟩
      | cons X rest ih =>
        intro init
        rcases ih (min init (X.lo j)) with ⟨h1, h2⟩
        refine ⟨le_trans h1 (min_le_left _ _), fun B hB => ?_⟩
        rcases List.mem_cons.mp hB with rfl | hmem
        · exact le_trans h1 (min_le_right _ _)
        · exact h2 B hmem
    exact (hfold S 0).2
  have hhi : ∀ B ∈ S, B.hi j ≤ hi0 := by
    have hfold : ∀ (L : List (OpenBox h)) (init : ℝ),
        init ≤ (L.foldl (fun acc B => max acc (B.hi j)) init) ∧
        ∀ B ∈ L, B.hi j ≤ (L.foldl (fun acc B => max acc (B.hi j)) init) := by
      intro L
      induction L with
      | nil => intro init; exact ⟨le_rfl, fun _ h => by cases h⟩
      | cons X rest ih =>
        intro init
        rcases ih (max init (X.hi j)) with ⟨h1, h2⟩
        refine ⟨le_trans (le_max_left _ _) h1, fun B hB => ?_⟩
        rcases List.mem_cons.mp hB with rfl | hmem
        · exact le_trans (le_max_right _ _) h1
        · exact h2 B hmem
    exact (hfold S 0).2
  have hlo_le_hi : lo0 ≤ hi0 := by
    cases S with
    | nil => simp [lo0, hi0]
    | cons B _ => exact le_trans (hlo B (List.mem_cons_self ..)) (le_trans (B.lt j).le (hhi B (List.mem_cons_self ..)))
  have hflo : f lo0 = 0 := by
    have : ∀ L : List (OpenBox h), (∀ B ∈ L, lo0 ≤ B.lo j) → (L.map fun B => B.leftVolFn j lo0).sum = 0 := by
      intro L hL
      induction L with
      | nil => simp
      | cons B rest ih =>
        simp only [List.map_cons, List.sum_cons]
        have hB : B.leftVolFn j lo0 = 0 := by
          unfold OpenBox.leftVolFn
          have h1 := hL B (List.mem_cons_self ..)
          rw [min_eq_right (le_trans h1 (B.lt j).le), max_eq_left (by linarith), zero_mul]
        rw [hB, zero_add]
        exact ih fun X hX => hL X (List.mem_cons_of_mem _ hX)
    exact this S hlo
  have hfhi : f hi0 = boxVolSum S := by
    have : ∀ L : List (OpenBox h), (∀ B ∈ L, B.hi j ≤ hi0) → (L.map fun B => B.leftVolFn j hi0).sum = boxVolSum L := by
      intro L hL
      induction L with
      | nil => simp [boxVolSum]
      | cons B rest ih =>
        simp only [boxVolSum, List.map_cons, List.sum_cons] at ih ⊢
        have hB : B.leftVolFn j hi0 = B.vol := by
          rw [OpenBox.leftVolFn, OpenBox.vol_eq_mul_restVol B j]
          have h1 := hL B (List.mem_cons_self ..)
          rw [min_eq_left h1, max_eq_right (sub_nonneg.mpr (B.lt j).le)]
        rw [hB, ih fun X hX => hL X (List.mem_cons_of_mem _ hX)]
    exact this S hhi
  have hv_mem : v ∈ Set.Icc (f lo0) (f hi0) := by rw [hflo, hfhi]; exact ⟨hv0, hv1⟩
  obtain ⟨c, _, hfc⟩ := intermediate_value_Icc hlo_le_hi hf_cont.continuousOn hv_mem
  exact ⟨c, (hf_eq c).trans hfc⟩

lemma box_brunn_minkowski_aux {h : ℕ} :
    ∀ N : ℕ, ∀ (A B : List (OpenBox h)),
      A.length + B.length ≤ N →
      A.Pairwise (fun P Q => Disjoint P.toSet Q.toSet) →
      B.Pairwise (fun P Q => Disjoint P.toSet Q.toSet) →
      ENNReal.ofReal ((2 : ℝ) ^ h * Real.sqrt (boxVolSum A * boxVolSum B)) ≤
        volume (boxUnion A + boxUnion B) := by
  intro N
  induction N with
  | zero =>
    intro A B hlen _ _
    have hA : A = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [hA, boxVolSum]
  | succ N ih =>
    intro A B hlen hPA hPB
    by_cases hA0 : A = []
    · simp [hA0, boxVolSum]
    by_cases hB0 : B = []
    · simp [hB0, boxVolSum]
    by_cases hA1 : A.length = 1
    · by_cases hB1 : B.length = 1
      · rcases List.length_eq_one_iff.mp hA1 with ⟨P, rfl⟩
        rcases List.length_eq_one_iff.mp hB1 with ⟨Q, rfl⟩
        have hsub : (P.add Q).toSet ⊆ boxUnion [P] + boxUnion [Q] := by
          simpa [boxUnion] using P.add_toSet_subset Q
        calc
          ENNReal.ofReal ((2 : ℝ) ^ h * Real.sqrt (boxVolSum [P] * boxVolSum [Q]))
              = ENNReal.ofReal ((2 : ℝ) ^ h * Real.sqrt (P.vol * Q.vol)) := by simp [boxVolSum]
          _ ≤ ENNReal.ofReal (P.add Q).vol := ENNReal.ofReal_le_ofReal (P.vol_add_ge Q)
          _ = volume (P.add Q).toSet := (P.add Q).volume_toSet.symm
          _ ≤ volume (boxUnion [P] + boxUnion [Q]) := measure_mono hsub
      · have hcomm : boxUnion A + boxUnion B = boxUnion B + boxUnion A := add_comm _ _
        have hmul : boxVolSum A * boxVolSum B = boxVolSum B * boxVolSum A := mul_comm _ _
        rw [hcomm, hmul]
        obtain ⟨P, Q, rest, rfl⟩ : ∃ P Q rest, B = P :: Q :: rest := by
          cases B with
          | nil => contradiction
          | cons P tail =>
            cases tail with
            | nil => simp at hB1
            | cons Q rest => exact ⟨P, Q, rest, rfl⟩
        rw [List.pairwise_cons] at hPB
        have hPQ : Disjoint P.toSet Q.toSet := hPB.1 Q (List.mem_cons_self ..)
        obtain ⟨j, hsep⟩ := OpenBox.disjoint_sep hPQ
        have hPB' : (P :: Q :: rest).Pairwise (fun X Y => Disjoint X.toSet Y.toSet) :=
          List.pairwise_cons.mpr hPB
        obtain ⟨c, hL_lt, hR_lt⟩ :
            ∃ c : ℝ, (cutLeftList (P :: Q :: rest) j c).length < (P :: Q :: rest).length ∧
              (cutRightList (P :: Q :: rest) j c).length < (P :: Q :: rest).length := by
          rcases hsep with h1 | h1
          · exact ⟨P.hi j,
              cutLeftList_length_lt (List.mem_cons_of_mem _ (List.mem_cons_self ..)) h1,
              cutRightList_length_lt (List.mem_cons_self ..) le_rfl⟩
          · exact ⟨Q.hi j,
              cutLeftList_length_lt (List.mem_cons_self ..) h1,
              cutRightList_length_lt (List.mem_cons_of_mem _ (List.mem_cons_self ..)) le_rfl⟩
        let BL := cutLeftList (P :: Q :: rest) j c
        let BR := cutRightList (P :: Q :: rest) j c
        have hvB : 0 < boxVolSum (P :: Q :: rest) := boxVolSum_pos (by simp)
        let lam := boxVolSum BL / boxVolSum (P :: Q :: rest)
        have hlam0 : 0 ≤ lam := div_nonneg (boxVolSum_nonneg BL) hvB.le
        have hlam1 : lam ≤ 1 := (div_le_one hvB).mpr (by
          linarith [boxVolSum_cut_add (P :: Q :: rest) j c, boxVolSum_nonneg BR])
        obtain ⟨c', hc'⟩ := exists_cut_vol A j (mul_nonneg hlam0 (boxVolSum_nonneg A))
          (by nlinarith [boxVolSum_nonneg A])
        let AL := cutLeftList A j c'
        let AR := cutRightList A j c'
        have hAL_eq : boxVolSum AL = lam * boxVolSum A := hc'
        have hAR_eq : boxVolSum AR = (1 - lam) * boxVolSum A := by
          linarith [boxVolSum_cut_add A j c']
        have hBL_eq : boxVolSum BL = lam * boxVolSum (P :: Q :: rest) := by
          dsimp [lam]; exact (div_mul_cancel₀ _ hvB.ne').symm
        have hBR_eq : boxVolSum BR = (1 - lam) * boxVolSum (P :: Q :: rest) := by
          linarith [boxVolSum_cut_add (P :: Q :: rest) j c]
        have hBL_len : BL.length < (P :: Q :: rest).length := hL_lt
        have hBR_len : BR.length < (P :: Q :: rest).length := hR_lt
        have hAL_len : AL.length ≤ A.length := cutLeftList_length_le A j c'
        have hAR_len : AR.length ≤ A.length := cutRightList_length_le A j c'
        have hL_ind := ih BL AL (by omega)
          (cutLeftList_pairwise hPB' j c) (cutLeftList_pairwise hPA j c')
        have hR_ind := ih BR AR (by omega)
          (cutRightList_pairwise hPB' j c) (cutRightList_pairwise hPA j c')
        have hsubL : boxUnion BL + boxUnion AL ⊆ boxUnion (P :: Q :: rest) + boxUnion A :=
          Set.add_subset_add (boxUnion_cutLeft_subset _ j c).1 (boxUnion_cutLeft_subset _ j c').1
        have hsubR : boxUnion BR + boxUnion AR ⊆ boxUnion (P :: Q :: rest) + boxUnion A :=
          Set.add_subset_add (boxUnion_cutRight_subset _ j c).1 (boxUnion_cutRight_subset _ j c').1
        have hdisj : Disjoint (boxUnion BL + boxUnion AL) (boxUnion BR + boxUnion AR) := by
          rw [Set.disjoint_left]
          rintro x ⟨b1, hb1, a1, ha1, rfl⟩ ⟨b2, hb2, a2, ha2, heq⟩
          have h1 := (boxUnion_cutLeft_subset _ j c).2 b1 hb1
          have h2 := (boxUnion_cutLeft_subset _ j c').2 a1 ha1
          have h3 := (boxUnion_cutRight_subset _ j c).2 b2 hb2
          have h4 := (boxUnion_cutRight_subset _ j c').2 a2 ha2
          have hj : (b1 + a1) j = (b2 + a2) j := congrArg (fun f => f j) heq.symm
          simp only [Pi.add_apply] at hj
          linarith
        have hmR : MeasurableSet (boxUnion BR + boxUnion AR) :=
          ((isOpen_boxUnion BR).add_right).measurableSet
        have hvol_add : volume (boxUnion BL + boxUnion AL) + volume (boxUnion BR + boxUnion AR) ≤
            volume (boxUnion (P :: Q :: rest) + boxUnion A) := by
          rw [← measure_union hdisj hmR]
          exact measure_mono (Set.union_subset hsubL hsubR)
        have hsqL : Real.sqrt (boxVolSum BL * boxVolSum AL) =
            lam * Real.sqrt (boxVolSum (P :: Q :: rest) * boxVolSum A) := by
          rw [hBL_eq, hAL_eq]
          have : lam * boxVolSum (P :: Q :: rest) * (lam * boxVolSum A) =
              lam ^ 2 * (boxVolSum (P :: Q :: rest) * boxVolSum A) := by ring
          rw [this, Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hlam0]
        have hsqR : Real.sqrt (boxVolSum BR * boxVolSum AR) =
            (1 - lam) * Real.sqrt (boxVolSum (P :: Q :: rest) * boxVolSum A) := by
          rw [hBR_eq, hAR_eq]
          have : (1 - lam) * boxVolSum (P :: Q :: rest) * ((1 - lam) * boxVolSum A) =
              (1 - lam) ^ 2 * (boxVolSum (P :: Q :: rest) * boxVolSum A) := by ring
          rw [this, Real.sqrt_mul (sq_nonneg (1 - lam)), Real.sqrt_sq (by linarith)]
        have hsum_real :
            (2 : ℝ) ^ h * Real.sqrt (boxVolSum BL * boxVolSum AL) +
              (2 : ℝ) ^ h * Real.sqrt (boxVolSum BR * boxVolSum AR) =
              (2 : ℝ) ^ h * Real.sqrt (boxVolSum (P :: Q :: rest) * boxVolSum A) := by
          rw [hsqL, hsqR]; ring
        calc
          ENNReal.ofReal ((2 : ℝ) ^ h * Real.sqrt (boxVolSum (P :: Q :: rest) * boxVolSum A))
              = ENNReal.ofReal ((2 : ℝ) ^ h * Real.sqrt (boxVolSum BL * boxVolSum AL)) +
                ENNReal.ofReal ((2 : ℝ) ^ h * Real.sqrt (boxVolSum BR * boxVolSum AR)) := by
                rw [← ENNReal.ofReal_add (by positivity) (by positivity), hsum_real]
          _ ≤ volume (boxUnion BL + boxUnion AL) + volume (boxUnion BR + boxUnion AR) :=
                add_le_add hL_ind hR_ind
          _ ≤ volume (boxUnion (P :: Q :: rest) + boxUnion A) := hvol_add
    · obtain ⟨P, Q, rest, rfl⟩ : ∃ P Q rest, A = P :: Q :: rest := by
        cases A with
        | nil => contradiction
        | cons P tail =>
          cases tail with
          | nil => simp at hA1
          | cons Q rest => exact ⟨P, Q, rest, rfl⟩
      rw [List.pairwise_cons] at hPA
      have hPQ : Disjoint P.toSet Q.toSet := hPA.1 Q (List.mem_cons_self ..)
      obtain ⟨j, hsep⟩ := OpenBox.disjoint_sep hPQ
      have hPA' : (P :: Q :: rest).Pairwise (fun X Y => Disjoint X.toSet Y.toSet) :=
        List.pairwise_cons.mpr hPA
      obtain ⟨c, hL_lt, hR_lt⟩ :
          ∃ c : ℝ, (cutLeftList (P :: Q :: rest) j c).length < (P :: Q :: rest).length ∧
            (cutRightList (P :: Q :: rest) j c).length < (P :: Q :: rest).length := by
        rcases hsep with h1 | h1
        · exact ⟨P.hi j,
            cutLeftList_length_lt (List.mem_cons_of_mem _ (List.mem_cons_self ..)) h1,
            cutRightList_length_lt (List.mem_cons_self ..) le_rfl⟩
        · exact ⟨Q.hi j,
            cutLeftList_length_lt (List.mem_cons_self ..) h1,
            cutRightList_length_lt (List.mem_cons_of_mem _ (List.mem_cons_self ..)) le_rfl⟩
      let AL := cutLeftList (P :: Q :: rest) j c
      let AR := cutRightList (P :: Q :: rest) j c
      have hvA : 0 < boxVolSum (P :: Q :: rest) := boxVolSum_pos (by simp)
      let lam := boxVolSum AL / boxVolSum (P :: Q :: rest)
      have hlam0 : 0 ≤ lam := div_nonneg (boxVolSum_nonneg AL) hvA.le
      have hlam1 : lam ≤ 1 := (div_le_one hvA).mpr (by
        linarith [boxVolSum_cut_add (P :: Q :: rest) j c, boxVolSum_nonneg AR])
      obtain ⟨c', hc'⟩ := exists_cut_vol B j (mul_nonneg hlam0 (boxVolSum_nonneg B))
        (by nlinarith [boxVolSum_nonneg B])
      let BL := cutLeftList B j c'
      let BR := cutRightList B j c'
      have hBL_eq : boxVolSum BL = lam * boxVolSum B := hc'
      have hBR_eq : boxVolSum BR = (1 - lam) * boxVolSum B := by
        linarith [boxVolSum_cut_add B j c']
      have hAL_eq : boxVolSum AL = lam * boxVolSum (P :: Q :: rest) := by
        dsimp [lam]; exact (div_mul_cancel₀ _ hvA.ne').symm
      have hAR_eq : boxVolSum AR = (1 - lam) * boxVolSum (P :: Q :: rest) := by
        linarith [boxVolSum_cut_add (P :: Q :: rest) j c]
      have hAL_len : AL.length < (P :: Q :: rest).length := hL_lt
      have hAR_len : AR.length < (P :: Q :: rest).length := hR_lt
      have hBL_len : BL.length ≤ B.length := cutLeftList_length_le B j c'
      have hBR_len : BR.length ≤ B.length := cutRightList_length_le B j c'
      have hL_ind := ih AL BL (by omega)
        (cutLeftList_pairwise hPA' j c) (cutLeftList_pairwise hPB j c')
      have hR_ind := ih AR BR (by omega)
        (cutRightList_pairwise hPA' j c) (cutRightList_pairwise hPB j c')
      have hsubL : boxUnion AL + boxUnion BL ⊆ boxUnion (P :: Q :: rest) + boxUnion B :=
        Set.add_subset_add (boxUnion_cutLeft_subset _ j c).1 (boxUnion_cutLeft_subset _ j c').1
      have hsubR : boxUnion AR + boxUnion BR ⊆ boxUnion (P :: Q :: rest) + boxUnion B :=
        Set.add_subset_add (boxUnion_cutRight_subset _ j c).1 (boxUnion_cutRight_subset _ j c').1
      have hdisj : Disjoint (boxUnion AL + boxUnion BL) (boxUnion AR + boxUnion BR) := by
        rw [Set.disjoint_left]
        rintro x ⟨a1, ha1, b1, hb1, rfl⟩ ⟨a2, ha2, b2, hb2, heq⟩
        have h1 := (boxUnion_cutLeft_subset _ j c).2 a1 ha1
        have h2 := (boxUnion_cutLeft_subset _ j c').2 b1 hb1
        have h3 := (boxUnion_cutRight_subset _ j c).2 a2 ha2
        have h4 := (boxUnion_cutRight_subset _ j c').2 b2 hb2
        have hj : (a1 + b1) j = (a2 + b2) j := congrArg (fun f => f j) heq.symm
        simp only [Pi.add_apply] at hj
        linarith
      have hmR : MeasurableSet (boxUnion AR + boxUnion BR) :=
        ((isOpen_boxUnion AR).add_right).measurableSet
      have hvol_add : volume (boxUnion AL + boxUnion BL) + volume (boxUnion AR + boxUnion BR) ≤
          volume (boxUnion (P :: Q :: rest) + boxUnion B) := by
        rw [← measure_union hdisj hmR]
        exact measure_mono (Set.union_subset hsubL hsubR)
      have hsqL : Real.sqrt (boxVolSum AL * boxVolSum BL) =
          lam * Real.sqrt (boxVolSum (P :: Q :: rest) * boxVolSum B) := by
        rw [hAL_eq, hBL_eq]
        have : lam * boxVolSum (P :: Q :: rest) * (lam * boxVolSum B) =
            lam ^ 2 * (boxVolSum (P :: Q :: rest) * boxVolSum B) := by ring
        rw [this, Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hlam0]
      have hsqR : Real.sqrt (boxVolSum AR * boxVolSum BR) =
          (1 - lam) * Real.sqrt (boxVolSum (P :: Q :: rest) * boxVolSum B) := by
        rw [hAR_eq, hBR_eq]
        have : (1 - lam) * boxVolSum (P :: Q :: rest) * ((1 - lam) * boxVolSum B) =
            (1 - lam) ^ 2 * (boxVolSum (P :: Q :: rest) * boxVolSum B) := by ring
        rw [this, Real.sqrt_mul (sq_nonneg (1 - lam)), Real.sqrt_sq (by linarith)]
      have hsum_real :
          (2 : ℝ) ^ h * Real.sqrt (boxVolSum AL * boxVolSum BL) +
            (2 : ℝ) ^ h * Real.sqrt (boxVolSum AR * boxVolSum BR) =
            (2 : ℝ) ^ h * Real.sqrt (boxVolSum (P :: Q :: rest) * boxVolSum B) := by
        rw [hsqL, hsqR]; ring
      calc
        ENNReal.ofReal ((2 : ℝ) ^ h * Real.sqrt (boxVolSum (P :: Q :: rest) * boxVolSum B))
            = ENNReal.ofReal ((2 : ℝ) ^ h * Real.sqrt (boxVolSum AL * boxVolSum BL)) +
              ENNReal.ofReal ((2 : ℝ) ^ h * Real.sqrt (boxVolSum AR * boxVolSum BR)) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity), hsum_real]
        _ ≤ volume (boxUnion AL + boxUnion BL) + volume (boxUnion AR + boxUnion BR) :=
              add_le_add hL_ind hR_ind
        _ ≤ volume (boxUnion (P :: Q :: rest) + boxUnion B) := hvol_add

lemma exists_grid_cover {h : ℕ} {K : Set (Fin h → ℝ)} (hK : IsCompact K) {s : ℝ} (hs : 0 < s) :
    ∃ L : List (OpenBox h),
      L.Pairwise (fun P Q => Disjoint P.toSet Q.toSet) ∧
      volume K ≤ ENNReal.ofReal (boxVolSum L) ∧
      ∀ x ∈ boxUnion L, ∃ y ∈ K, dist x y ≤ s := by
  classical
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Fin h → ℝ)
  set M : ℤ := ⌈max R 0 / s⌉ + 1
  let boxZ : (Fin h → ℤ) → OpenBox h := fun z =>
    ⟨fun i => s * (z i : ℝ), fun i => s * ((z i : ℝ) + 1), fun i => by nlinarith⟩
  let closedZ : (Fin h → ℤ) → Set (Fin h → ℝ) := fun z =>
    Set.univ.pi fun i => Set.Icc (s * (z i : ℝ)) (s * ((z i : ℝ) + 1))
  let gridFinset : Finset (Fin h → ℤ) :=
    Fintype.piFinset fun _ : Fin h => Finset.Icc (-M) M
  let F : Finset (Fin h → ℤ) := gridFinset.filter fun z => (K ∩ closedZ z).Nonempty
  let L : List (OpenBox h) := F.toList.map boxZ
  refine ⟨L, ?_, ?_, ?_⟩
  · have hnd : F.toList.Nodup := Finset.nodup_toList F
    rw [List.pairwise_map]
    refine hnd.imp_of_mem fun {z₁ z₂} _ _ hne => ?_
    have hne_i : ∃ i : Fin h, z₁ i ≠ z₂ i := Function.ne_iff.mp hne
    rcases hne_i with ⟨i, hi⟩
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have h1 := hx₁ i (Set.mem_univ i)
    have h2 := hx₂ i (Set.mem_univ i)
    simp only [boxZ, Set.mem_Ioo] at h1 h2
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · have hle : (z₁ i : ℝ) + 1 ≤ (z₂ i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      nlinarith
    · have hle : (z₂ i : ℝ) + 1 ≤ (z₁ i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      nlinarith
  · have hK_sub : K ⊆ ⋃ z ∈ F, closedZ z := by
      intro x hx
      let z : Fin h → ℤ := fun i => ⌊x i / s⌋
      have hx_closed : x ∈ closedZ z := fun i _ => by
        simp only [Set.mem_Icc, z]
        constructor
        · have h1 := (le_div_iff₀ hs).mp (Int.floor_le (x i / s))
          linarith
        · have h2 := (div_le_iff₀ hs).mp (Int.lt_floor_add_one (x i / s)).le
          linarith
      have hz_grid : z ∈ gridFinset := by
        rw [Fintype.mem_piFinset]
        intro i
        rw [Finset.mem_Icc]
        have hxb : dist x 0 ≤ R := Metric.mem_closedBall.mp (hR hx)
        have hxi : |x i| ≤ R := by
          have := dist_le_pi_dist x 0 i
          simp only [Pi.zero_apply, Real.dist_eq, sub_zero] at this
          exact le_trans this hxb
        have hxi' : |x i| ≤ max R 0 := le_trans hxi (le_max_left _ _)
        have hle_R : x i / s ≤ max R 0 / s :=
          div_le_div_of_nonneg_right (le_trans (le_abs_self _) hxi') hs.le
        have hge_R : -(max R 0 / s) ≤ x i / s := by
          rw [← neg_div]
          exact div_le_div_of_nonneg_right (by linarith [neg_abs_le (x i)]) hs.le
        have hceil := Int.le_ceil (max R 0 / s)
        have h1 : z i ≤ M := by
          have : (z i : ℝ) ≤ (M : ℝ) := by
            have := Int.floor_le (x i / s)
            push_cast [M]
            linarith
          exact_mod_cast this
        have h2 : -M ≤ z i := by
          have : ((-M : ℤ) : ℝ) < (z i : ℝ) + 1 := by
            have := Int.lt_floor_add_one (x i / s)
            push_cast [M]
            linarith
          have : -M < z i + 1 := by exact_mod_cast this
          omega
        exact ⟨h2, h1⟩
      have hzF : z ∈ F := Finset.mem_filter.mpr ⟨hz_grid, ⟨x, hx, hx_closed⟩⟩
      exact Set.mem_biUnion hzF hx_closed
    have hvol_closed : ∀ z : Fin h → ℤ, volume (closedZ z) = ENNReal.ofReal (boxZ z).vol := by
      intro z
      rw [← (boxZ z).volume_toSet]
      dsimp only [closedZ, OpenBox.toSet]
      rw [MeasureTheory.volume_pi, Measure.pi_pi, Measure.pi_pi]
      simp [boxZ, Real.volume_Icc, Real.volume_Ioo]
    have hsum_eq : (∑ z ∈ F, (boxZ z).vol) = boxVolSum L := by
      rw [boxVolSum, show L = F.toList.map boxZ from rfl, List.map_map]
      change (F.val.map fun z => (boxZ z).vol).sum = (F.toList.map fun z => (boxZ z).vol).sum
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    calc
      volume K ≤ volume (⋃ z ∈ F, closedZ z) := measure_mono hK_sub
      _ ≤ ∑ z ∈ F, volume (closedZ z) := measure_biUnion_finset_le F closedZ
      _ = ∑ z ∈ F, ENNReal.ofReal (boxZ z).vol := Finset.sum_congr rfl fun z _ => hvol_closed z
      _ = ENNReal.ofReal (∑ z ∈ F, (boxZ z).vol) :=
            (ENNReal.ofReal_sum_of_nonneg fun z _ => (boxZ z).vol_nonneg).symm
      _ = ENNReal.ofReal (boxVolSum L) := by rw [hsum_eq]
  · intro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨B, hB, hxB⟩
    rcases List.mem_map.mp hB with ⟨z, hzL, rfl⟩
    have hzF : z ∈ F := Finset.mem_toList.mp hzL
    rcases (Finset.mem_filter.mp hzF).2 with ⟨y, hyK, hyZ⟩
    refine ⟨y, hyK, ?_⟩
    rw [dist_pi_le_iff hs.le]
    intro i
    have h1 := hxB i (Set.mem_univ i)
    have h2 := hyZ i (Set.mem_univ i)
    simp only [boxZ, Set.mem_Ioo] at h1
    simp only [closedZ, Set.mem_Icc] at h2
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith

lemma compact_brunn_minkowski_pi {h : ℕ} {K₁ K₂ : Set (Fin h → ℝ)}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) :
    ENNReal.ofReal ((2 : ℝ) ^ h * Real.sqrt ((volume K₁).toReal * (volume K₂).toReal)) ≤
      volume (K₁ + K₂) := by
  have hK12 : IsCompact (K₁ + K₂) := hK₁.add hK₂
  let T : ℕ → Set (Fin h → ℝ) := fun m =>
    Metric.cthickening (2 / ((m : ℝ) + 1)) (K₁ + K₂)
  have hT_meas : ∀ m, NullMeasurableSet (T m) volume := fun m =>
    Metric.isClosed_cthickening.nullMeasurableSet
  have hT_anti : Antitone T := by
    intro m n hmn
    apply Metric.cthickening_mono
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    exact div_le_div_of_nonneg_left (by norm_num) hm hmn'
  have hT_fin : ∃ m, volume (T m) ≠ ∞ :=
    ⟨0, (hK12.cthickening).measure_lt_top.ne⟩
  have hT_inter : (⋂ m, T m) = K₁ + K₂ := by
    ext x
    simp only [Set.mem_iInter, T, Metric.mem_cthickening_iff]
    constructor
    · intro hx
      have hinf : Metric.infEDist x (K₁ + K₂) = 0 := by
        refine le_antisymm ?_ bot_le
        refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
        rw [zero_add]
        have hε_pos : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
        obtain ⟨m, hm⟩ := exists_nat_gt (2 / (ε : ℝ))
        have hle : 2 / ((m : ℝ) + 1) ≤ (ε : ℝ) := by
          have hm1 : 2 / (ε : ℝ) < (m : ℝ) + 1 := lt_trans hm (lt_add_one _)
          have hmul : 2 < ((m : ℝ) + 1) * (ε : ℝ) := by
            have := (div_lt_iff₀ hε_pos).mp hm1
            linarith
          exact (div_le_iff₀ (by positivity)).mpr (by linarith)
        exact le_trans (hx m) (le_trans (ENNReal.ofReal_le_ofReal hle) (by simp))
      rw [← hK12.isClosed.closure_eq, Metric.mem_closure_iff_infEDist_zero]
      exact hinf
    · intro hx m
      exact (Metric.mem_cthickening_iff).mp (Metric.self_subset_cthickening (K₁ + K₂) hx)
  have hbound : ∀ m : ℕ,
      ENNReal.ofReal ((2 : ℝ) ^ h * Real.sqrt ((volume K₁).toReal * (volume K₂).toReal)) ≤
        volume (T m) := by
    intro m
    set s : ℝ := 1 / ((m : ℝ) + 1)
    have hs : 0 < s := by positivity
    obtain ⟨L₁, hP₁, hV₁, hD₁⟩ := exists_grid_cover hK₁ hs
    obtain ⟨L₂, hP₂, hV₂, hD₂⟩ := exists_grid_cover hK₂ hs
    have hsub : boxUnion L₁ + boxUnion L₂ ⊆ T m := by
      rintro x ⟨u, hu, v, hv, rfl⟩
      obtain ⟨y₁, hy₁, hd₁⟩ := hD₁ u hu
      obtain ⟨y₂, hy₂, hd₂⟩ := hD₂ v hv
      have hdist : dist (u + v) (y₁ + y₂) ≤ 2 / ((m : ℝ) + 1) := by
        calc
          dist (u + v) (y₁ + y₂) ≤ dist u y₁ + dist v y₂ := dist_add_add_le u v y₁ y₂
          _ ≤ s + s := add_le_add hd₁ hd₂
          _ = 2 / ((m : ℝ) + 1) := by ring
      exact Metric.mem_cthickening_of_dist_le (u + v) (y₁ + y₂) _ _ (Set.add_mem_add hy₁ hy₂) hdist
    have hle1 : (volume K₁).toReal ≤ boxVolSum L₁ := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hV₁
      rwa [ENNReal.toReal_ofReal (boxVolSum_nonneg L₁)] at this
    have hle2 : (volume K₂).toReal ≤ boxVolSum L₂ := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hV₂
      rwa [ENNReal.toReal_ofReal (boxVolSum_nonneg L₂)] at this
    calc
      ENNReal.ofReal ((2 : ℝ) ^ h * Real.sqrt ((volume K₁).toReal * (volume K₂).toReal))
          ≤ ENNReal.ofReal ((2 : ℝ) ^ h * Real.sqrt (boxVolSum L₁ * boxVolSum L₂)) := by
            apply ENNReal.ofReal_le_ofReal
            exact mul_le_mul_of_nonneg_left
              (Real.sqrt_le_sqrt (mul_le_mul hle1 hle2 ENNReal.toReal_nonneg (boxVolSum_nonneg L₁)))
              (by positivity)
      _ ≤ volume (boxUnion L₁ + boxUnion L₂) :=
            box_brunn_minkowski_aux (L₁.length + L₂.length) L₁ L₂ le_rfl hP₁ hP₂
      _ ≤ volume (T m) := measure_mono hsub
  have htend := MeasureTheory.tendsto_measure_iInter_atTop hT_meas hT_anti hT_fin
  rw [hT_inter] at htend
  exact ge_of_tendsto htend (Filter.Eventually.of_forall hbound)

lemma compact_brunn_minkowski_euclidean {h : ℕ}
    {K₁ K₂ : Set (EuclideanSpace ℝ (Fin h))} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) :
    ENNReal.ofReal ((2 : ℝ) ^ h * Real.sqrt ((volume K₁).toReal * (volume K₂).toReal)) ≤
      volume (K₁ + K₂) := by
  let e := (MeasurableEquiv.toLp 2 (Fin h → ℝ)).symm
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin h)
  have hcont : Continuous e := PiLp.continuous_ofLp 2 _
  have himg_vol : ∀ S : Set (EuclideanSpace ℝ (Fin h)), volume (e '' S) = volume S := by
    intro S
    rw [← e.preimage_symm, hmp.symm.measure_preimage_emb e.symm.measurableEmbedding]
  have himg_add : e '' (K₁ + K₂) = e '' K₁ + e '' K₂ := by
    ext z
    constructor
    · rintro ⟨w, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨e a, ⟨a, ha, rfl⟩, e b, ⟨b, hb, rfl⟩, rfl⟩
    · rintro ⟨u, ⟨a, ha, rfl⟩, v, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, Set.add_mem_add ha hb, rfl⟩
  rw [← himg_vol K₁, ← himg_vol K₂, ← himg_vol (K₁ + K₂), himg_add]
  exact compact_brunn_minkowski_pi (hK₁.image hcont) (hK₂.image hcont)

end OMA.P_mo_484748_BM


/-!
Proof of the weighted isodiametric bound, reduced to the planar isodiametric inequality.

Route (layer cake): with f x = infDist x (frontier R),
  ∫_R f = ∫_{t>0} |{x ∈ R : t < f x}| dt.
For x ∈ R the open ball of radius f x lies in R (the ball is connected and misses the frontier).
Hence the superlevel set A_t = {x ∈ R : t < f x} has diameter ≤ 1 - 2t (and is empty for t > 1/2),
so by the isodiametric inequality |A_t| ≤ π (1 - 2t)^2 / 4, and ∫_0^{1/2} π (1-2t)^2/4 dt = π/24.
The only missing ingredient is the planar isodiametric inequality `isodiametric` below.
-/

namespace OMA.P_mo_484748

open MeasureTheory Set Metric
open scoped Pointwise

abbrev E := EuclideanSpace ℝ (Fin 2)

/-- MISSING LEMMA (planar isodiametric inequality, Bieberbach 1915): a bounded plane set of
diameter `d` has (outer) Lebesgue measure at most `π d^2 / 4`. Not in Mathlib. -/
lemma isodiametric (A : Set E) (hA : Bornology.IsBounded A) :
    volume A ≤ ENNReal.ofReal (Real.pi / 4 * diam A ^ 2) := by
  have hK : IsCompact (closure A) := hA.isCompact_closure
  have hKb : Bornology.IsBounded (closure A) := hA.closure
  have hd : diam (closure A) = diam A := Metric.diam_closure A
  have hd0 : 0 ≤ diam A := Metric.diam_nonneg
  have hBM := OMA.P_mo_484748_BM.compact_brunn_minkowski_euclidean (h := 2) hK hK.neg
  have hneg : volume (-(closure A)) = volume (closure A) := Measure.measure_neg volume _
  rw [hneg] at hBM
  have hfin : volume (closure A) ≠ ⊤ := hK.measure_lt_top.ne
  set v := (volume (closure A)).toReal with hv
  have hsq : Real.sqrt (v * v) = v := Real.sqrt_mul_self ENNReal.toReal_nonneg
  rw [hsq] at hBM
  have hsub : closure A + -(closure A) ⊆ closedBall (0 : E) (diam A) := by
    rintro _ ⟨x, hx, z, hz, rfl⟩
    have hz' : -z ∈ closure A := Set.mem_neg.mp hz
    rw [mem_closedBall, dist_zero_right]
    have := dist_le_diam_of_mem hKb hx hz'
    rw [hd, dist_eq_norm, sub_neg_eq_add] at this
    exact this
  have h1 : ENNReal.ofReal ((2 : ℝ) ^ 2 * v) ≤ ENNReal.ofReal (diam A ^ 2 * Real.pi) := by
    refine hBM.trans ((measure_mono hsub).trans ?_)
    rw [EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow hd0,
      ← ENNReal.ofReal_mul (by positivity)]
  have h2 : (2 : ℝ) ^ 2 * v ≤ diam A ^ 2 * Real.pi := by
    rwa [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  calc volume A ≤ volume (closure A) := measure_mono subset_closure
    _ = ENNReal.ofReal v := (ENNReal.ofReal_toReal hfin).symm
    _ ≤ ENNReal.ofReal (Real.pi / 4 * diam A ^ 2) := by
      apply ENNReal.ofReal_le_ofReal
      nlinarith

/-- The open ball of radius `infDist x (frontier R)` around a point `x ∈ R` lies in `R`. -/
lemma ball_subset (R : Set E) {x : E} (hx : x ∈ R) :
    ball x (infDist x (frontier R)) ⊆ R := by
  set r := infDist x (frontier R)
  rcases le_or_gt r 0 with hr | hr
  · rw [ball_eq_empty.mpr hr]; exact empty_subset _
  have hmiss : ∀ y ∈ ball x r, y ∉ frontier R := fun y hy =>
    notMem_of_dist_lt_infDist (by rw [dist_comm]; exact hy)
  have hsub : ball x r ⊆ interior R ∪ (closure R)ᶜ := by
    intro y hy
    by_cases hc : y ∈ closure R
    · left
      rw [closure_eq_interior_union_frontier] at hc
      rcases hc with h | h
      · exact h
      · exact absurd h (hmiss y hy)
    · right; exact hc
  have hxint : x ∈ interior R := by
    have hxc : x ∈ closure R := subset_closure hx
    rw [closure_eq_interior_union_frontier] at hxc
    rcases hxc with h | h
    · exact h
    · exact absurd h (hmiss x (mem_ball_self hr))
  have hdisj : Disjoint (interior R) (closure R)ᶜ :=
    Disjoint.mono_left interior_subset_closure disjoint_compl_right
  have := (isPreconnected_ball (x := x) (r := r)).subset_left_of_subset_union isOpen_interior
    isClosed_closure.isOpen_compl hdisj hsub ⟨x, mem_ball_self hr, hxint⟩
  exact this.trans interior_subset

/-- Two points whose distance to the frontier exceeds `t` are at distance at most `diam R - 2t`. -/
lemma dist_add_le (R : Set E) (hb : Bornology.IsBounded R) {t : ℝ} {x y : E}
    (hx : x ∈ R) (hy : y ∈ R) (hxt : t < infDist x (frontier R))
    (hyt : t < infDist y (frontier R)) : dist x y + 2 * t ≤ diam R := by
  -- a unit vector `u` with `y - x = ‖y - x‖ • u`
  obtain ⟨u, hu1, hu⟩ : ∃ u : E, ‖u‖ = 1 ∧ y - x = ‖y - x‖ • u := by
    by_cases hxy : y - x = 0
    · refine ⟨EuclideanSpace.single 0 1, by simp, ?_⟩
      rw [hxy]; simp
    · refine ⟨‖y - x‖⁻¹ • (y - x), ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hxy)]
      · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hxy), one_smul]
  -- for every `s < t` with `0 ≤ s`, the points `y + s u` and `x - s u` lie in `R`
  have key : ∀ s, 0 ≤ s → s < t → dist x y + 2 * s ≤ diam R := by
    intro s hs0 hst
    have h1 : y + s • u ∈ R := ball_subset R hy (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu1, mul_one,
        Real.norm_of_nonneg hs0]; linarith)
    have h2 : x - s • u ∈ R := ball_subset R hx (by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hu1, mul_one,
        Real.norm_of_nonneg hs0]; linarith)
    have hd := dist_le_diam_of_mem hb h1 h2
    have : dist (y + s • u) (x - s • u) = dist x y + 2 * s := by
      rw [dist_eq_norm, dist_comm, dist_eq_norm]
      have : y + s • u - (x - s • u) = (‖y - x‖ + 2 * s) • u := by
        rw [add_smul, ← hu]; module
      rw [this, norm_smul, hu1, mul_one, Real.norm_of_nonneg (by positivity)]
    linarith
  rcases le_or_gt t 0 with ht | ht
  · have := key 0 le_rfl
    -- t ≤ 0: use s = 0 if 0 < t fails; argue directly
    have h0 : dist x y ≤ diam R := dist_le_diam_of_mem hb hx hy
    linarith
  · by_contra hcon
    push Not at hcon
    -- choose s < t close to t
    obtain ⟨s, hs1, hs2⟩ : ∃ s, max 0 ((diam R - dist x y) / 2) < s ∧ s < t :=
      exists_between (max_lt ht (by linarith))
    have := key s ((le_max_left _ _).trans hs1.le) hs2
    have := (le_max_right _ _).trans_lt hs1
    linarith

lemma level_measure (R : Set E) (hb : Bornology.IsBounded R) (hd : diam R ≤ 1) {t : ℝ}
    (ht : 0 < t) :
    volume ({x | t < infDist x (frontier R)} ∩ R) ≤
      (Iic (1 / 2 : ℝ)).indicator (fun t => ENNReal.ofReal (Real.pi / 4 * (1 - 2 * t) ^ 2)) t := by
  set A := {x | t < infDist x (frontier R)} ∩ R
  rcases A.eq_empty_or_nonempty with hA | ⟨x, hx⟩
  · rw [hA, measure_empty]; exact zero_le
  have h2t : 2 * t ≤ 1 := by
    have := dist_add_le R hb hx.2 hx.2 hx.1 hx.1
    rw [dist_self] at this; linarith
  rw [indicator_of_mem (show t ∈ Iic (1 / 2 : ℝ) by simp; linarith)]
  have hdA : diam A ≤ 1 - 2 * t :=
    diam_le_of_forall_dist_le (by linarith) fun y hy z hz => by
      have := dist_add_le R hb hy.2 hz.2 hy.1 hz.1; linarith
  refine (isodiametric A (hb.subset inter_subset_right)).trans (ENNReal.ofReal_le_ofReal ?_)
  have h0 : 0 ≤ diam A := diam_nonneg
  have : diam A ^ 2 ≤ (1 - 2 * t) ^ 2 := pow_le_pow_left₀ h0 hdA 2
  have := Real.pi_pos
  nlinarith

lemma poly_integral :
    ∫ t in Ioc (0 : ℝ) (1 / 2), Real.pi / 4 * (1 - 2 * t) ^ 2 = Real.pi / 24 := by
  rw [← intervalIntegral.integral_of_le (by norm_num)]
  have : ∀ t : ℝ, Real.pi / 4 * (1 - 2 * t) ^ 2 =
      Real.pi * (1 / 4 - t + t ^ 2) := fun t => by ring
  simp_rw [this]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add,
    intervalIntegral.integral_sub]
  · simp; ring
  all_goals first
    | exact intervalIntegrable_const
    | exact continuous_id.intervalIntegrable _ _
    | exact (continuous_pow 2).intervalIntegrable _ _
    | exact (continuous_const.sub continuous_id).intervalIntegrable _ _

theorem main_proof :
    ∀ R : Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet R → Bornology.IsBounded R →
      Metric.diam R ≤ 1 → OMA.S_mo_484748.weightedArea R ≤ Real.pi / 24 := by
  intro R hR hb hd
  unfold OMA.S_mo_484748.weightedArea
  set f : E → ℝ := fun x => infDist x (frontier R)
  have hfc : Continuous f := continuous_infDist_pt _
  have hfn : ∀ x, 0 ≤ f x := fun x => infDist_nonneg
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hfn)
    hfc.aestronglyMeasurable]
  have hpi : 0 ≤ Real.pi / 24 := by positivity
  apply ENNReal.toReal_le_of_le_ofReal hpi
  rw [lintegral_eq_lintegral_meas_lt _ (Filter.Eventually.of_forall hfn)
    hfc.measurable.aemeasurable]
  calc ∫⁻ t in Ioi 0, (volume.restrict R) {a | t < f a}
      ≤ ∫⁻ t in Ioi 0, (Iic (1 / 2 : ℝ)).indicator
          (fun t => ENNReal.ofReal (Real.pi / 4 * (1 - 2 * t) ^ 2)) t := by
        refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
        rw [Measure.restrict_apply (measurableSet_lt measurable_const hfc.measurable)]
        exact level_measure R hb hd ht
    _ = ∫⁻ t in Ioc 0 (1 / 2 : ℝ), ENNReal.ofReal (Real.pi / 4 * (1 - 2 * t) ^ 2) := by
        rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
          Iic_inter_Ioi]
    _ = ENNReal.ofReal (Real.pi / 24) := by
        rw [← poly_integral, ofReal_integral_eq_lintegral_ofReal]
        · exact (Continuous.integrableOn_Ioc (by fun_prop))
        · exact Filter.Eventually.of_forall fun t => by positivity

end OMA.P_mo_484748

theorem OMA.solution : type_of% @OMA.S_mo_484748.main := OMA.P_mo_484748.main_proof
