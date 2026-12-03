import OMAStatements.S_mo_87386
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

namespace OMA.S_mo_87386.Proof

open Filter Topology
open scoped Classical

/-! ### Part 1: `overlapCount w F n = (occurs (wordPrefix w n) F).card` -/

section OverlapCount

private def occ1 (w : ℕ → Letter) (t : Pattern) (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => w i.val = t 0

private def occ2 (w : ℕ → Letter) (t : Pattern) (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ w p.1.val = t 0 ∧ w p.2.val = t 1

private def occ3 (w : ℕ → Letter) (t : Pattern) (n : ℕ) : Finset (Triple n) :=
  Finset.univ.filter fun v => StrictMono v ∧ wordPrefix w n ∘ v = t

private lemma scan_spec (w : ℕ → Letter) (t : Pattern) (n : ℕ) :
    (scan w t n).1 = (occ1 w t n).card ∧
    (scan w t n).2.1 = (occ2 w t n).card ∧
    (scan w t n).2.2 = (occ3 w t n).card := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩ <;> simp [scan, occ1, occ2, occ3]
  | succ n ih =>
    rcases ih with ⟨h1, h2, h3⟩
    have hcard1 : (occ1 w t (n + 1)).card = (occ1 w t n).card + (if w n = t 0 then 1 else 0) := by
      have hsplit : occ1 w t (n + 1) =
          (occ1 w t n).map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ ∪
          (if w n = t 0 then {Fin.last n} else ∅) := by
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · by_cases hw : w n = t 0 <;> simp [occ1, hw]
        · by_cases hw : w n = t 0 <;> simp [occ1, hw, Fin.castSucc_ne_last]
      have hdisj : Disjoint ((occ1 w t n).map ⟨Fin.castSucc, Fin.castSucc_injective n⟩)
          (if w n = t 0 then {Fin.last n} else ∅) := by
        rw [Finset.disjoint_left]
        intro x hx hx2
        rcases Finset.mem_map.mp hx with ⟨j, _, rfl⟩
        split_ifs at hx2 with hw
        · simp [Fin.castSucc_ne_last] at hx2
        · simp at hx2
      rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map]
      split_ifs <;> simp
    have hcard2 : (occ2 w t (n + 1)).card =
        (occ2 w t n).card + (if w n = t 1 then (occ1 w t n).card else 0) := by
      let fOld : Fin n × Fin n → Fin (n + 1) × Fin (n + 1) :=
        fun p => (p.1.castSucc, p.2.castSucc)
      have hfOld_inj : Function.Injective fOld := fun p q h =>
        Prod.ext
          (Fin.castSucc_injective n (congrArg Prod.fst h))
          (Fin.castSucc_injective n (congrArg Prod.snd h))
      let fNew : Fin n → Fin (n + 1) × Fin (n + 1) :=
        fun i => (i.castSucc, Fin.last n)
      have hfNew_inj : Function.Injective fNew := fun i j h =>
        Fin.castSucc_injective n (congrArg Prod.fst h)
      let old2 : Finset (Fin (n + 1) × Fin (n + 1)) := (occ2 w t n).image fOld
      let new2 : Finset (Fin (n + 1) × Fin (n + 1)) :=
        if w n = t 1 then (occ1 w t n).image fNew else ∅
      have hsplit : occ2 w t (n + 1) = old2 ∪ new2 := by
        ext ⟨i, j⟩
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · refine Fin.lastCases ?_ (fun i' => ?_) i
          · by_cases hw : w n = t 1 <;>
              simp [occ2, old2, new2, fOld, fNew, hw, Fin.castSucc_ne_last]
          · by_cases hw : w n = t 1
            · simp [occ2, old2, new2, occ1, fOld, fNew, hw,
                Fin.castSucc_lt_last, Fin.castSucc_ne_last]
            · simp [occ2, old2, new2, fOld, hw, Fin.castSucc_ne_last]
        · refine Fin.lastCases ?_ (fun i' => ?_) i
          · by_cases hw : w n = t 1 <;>
              simp [occ2, old2, new2, fOld, fNew, hw,
                not_lt.mpr (Fin.le_last _), Fin.castSucc_ne_last]
          · by_cases hw : w n = t 1
            · simp [occ2, old2, new2, fOld, fNew, hw, (Fin.castSucc_ne_last j').symm]
            · simp [occ2, old2, new2, fOld, hw]
      have hdisj : Disjoint old2 new2 := by
        rw [Finset.disjoint_left]
        intro x hx hx2
        rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
        simp only [new2] at hx2
        split_ifs at hx2 with hw
        · rcases Finset.mem_image.mp hx2 with ⟨i, _, hi⟩
          exact Fin.castSucc_ne_last p.2 (congrArg Prod.snd hi).symm
        · simp at hx2
      rw [hsplit, Finset.card_union_of_disjoint hdisj]
      simp only [old2, new2, Finset.card_image_of_injective _ hfOld_inj]
      split_ifs
      · rw [Finset.card_image_of_injective _ hfNew_inj]
      · simp
    have hcard3 : (occ3 w t (n + 1)).card =
        (occ3 w t n).card + (if w n = t 2 then (occ2 w t n).card else 0) := by
      let old3 : Finset (Triple (n + 1)) :=
        (occ3 w t n).map ⟨fun v k => (v k).castSucc, fun u v h => by
          funext k
          exact Fin.castSucc_injective n (congrFun h k)⟩
      let mkNew : Fin n × Fin n → Triple (n + 1) := fun p k =>
        if k = 0 then p.1.castSucc else if k = 1 then p.2.castSucc else Fin.last n
      have hmkNew_inj : Function.Injective mkNew := by
        intro p q h
        exact Prod.ext
          (Fin.castSucc_injective n (by simpa [mkNew] using congrFun h 0))
          (Fin.castSucc_injective n (by simpa [mkNew] using congrFun h 1))
      let new3 : Finset (Triple (n + 1)) :=
        if w n = t 2 then (occ2 w t n).map ⟨mkNew, hmkNew_inj⟩ else ∅
      have hsplit : occ3 w t (n + 1) = old3 ∪ new3 := by
        ext v
        simp only [Finset.mem_union, occ3, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hsm, hwt⟩
          by_cases hlast : v 2 = Fin.last n
          · right
            have hw2 : w n = t 2 := by
              have h := congrFun hwt 2
              simpa [wordPrefix, hlast] using h
            simp only [new3, hw2, ↓reduceIte, Finset.mem_map, Function.Embedding.coeFn_mk]
            have hv0_lt : (v 0).val < n := by
              have hlt : v 0 < v 2 := hsm (by decide : (0 : Fin 3) < 2)
              rw [hlast] at hlt
              exact hlt
            have hv1_lt : (v 1).val < n := by
              have hlt : v 1 < v 2 := hsm (by decide : (1 : Fin 3) < 2)
              rw [hlast] at hlt
              exact hlt
            refine ⟨(⟨(v 0).val, hv0_lt⟩, ⟨(v 1).val, hv1_lt⟩), ?_, ?_⟩
            · simp only [occ2, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨hsm (by decide : (0 : Fin 3) < 1), ?_, ?_⟩
              · exact congrFun hwt 0
              · exact congrFun hwt 1
            · funext k
              fin_cases k
              · ext; simp [mkNew]
              · ext; simp [mkNew]
              · simp [mkNew, hlast]
          · left
            simp only [old3, Finset.mem_map, occ3, Finset.mem_filter,
              Finset.mem_univ, true_and]
            have hlt_all : ∀ k : Fin 3, (v k).val < n := by
              intro k
              have hle : v k ≤ v 2 := hsm.monotone (by omega)
              have hlt2 : (v 2).val < n := by
                have hle2 : (v 2).val ≤ n := Nat.lt_succ_iff.mp (v 2).isLt
                have hne2 : (v 2).val ≠ n := fun h => hlast (Fin.ext h)
                omega
              exact lt_of_le_of_lt hle hlt2
            refine ⟨fun k => ⟨(v k).val, hlt_all k⟩, ⟨?_, ?_⟩, ?_⟩
            · intro i j hij
              exact hsm hij
            · funext k
              exact congrFun hwt k
            · funext k
              ext
              rfl
        · intro hmem
          rcases hmem with hold | hnew
          · simp only [old3, Finset.mem_map, occ3, Finset.mem_filter,
              Finset.mem_univ, true_and] at hold
            rcases hold with ⟨u, ⟨hsm, hwt⟩, rfl⟩
            refine ⟨fun i j hij => ?_, ?_⟩
            · exact Fin.castSucc_lt_castSucc_iff.mpr (hsm hij)
            · funext k
              exact congrFun hwt k
          · simp only [new3] at hnew
            split_ifs at hnew with hw2
            · simp only [Finset.mem_map, Function.Embedding.coeFn_mk, occ2, Finset.mem_filter,
                Finset.mem_univ, true_and] at hnew
              rcases hnew with ⟨p, ⟨hp, hw0, hw1⟩, rfl⟩
              refine ⟨?_, ?_⟩
              · intro i j hij
                fin_cases i <;> fin_cases j <;> simp [mkNew, hp, Fin.castSucc_lt_last] at hij ⊢
              · funext k
                fin_cases k <;> simp [mkNew, wordPrefix, hw0, hw1, hw2]
            · simp at hnew
      have hdisj : Disjoint old3 new3 := by
        rw [Finset.disjoint_left]
        intro v hv hv2
        rcases Finset.mem_map.mp hv with ⟨u, _, rfl⟩
        simp only [new3] at hv2
        split_ifs at hv2 with hw2
        · rcases Finset.mem_map.mp hv2 with ⟨p, _, hp⟩
          have h2 := congrFun hp 2
          simp only [mkNew, Function.Embedding.coeFn_mk] at h2
          exact Fin.castSucc_ne_last (u 2) h2.symm
        · simp at hv2
      rw [hsplit, Finset.card_union_of_disjoint hdisj]
      simp only [old3, new3, Finset.card_map]
      split_ifs <;> simp
    simp only [scan]
    refine ⟨?_, ?_, ?_⟩
    · rw [hcard1, h1]
    · rw [hcard2, h2, h1]
    · rw [hcard3, h3, h2]

private lemma overlapCount_eq_card_occurs (w : ℕ → Letter) (F : Finset Pattern) (n : ℕ) :
    overlapCount w F n = (occurs (wordPrefix w n) F).card := by
  unfold overlapCount
  have hterm : ∀ t ∈ F, (scan w t n).2.2 = (occ3 w t n).card := fun t _ => (scan_spec w t n).2.2
  rw [Finset.sum_congr rfl hterm, ← Finset.card_biUnion]
  · congr 1
    ext v
    simp [occ3, occurs, and_comm]
  · intro t₁ _ t₂ _ hne
    change Disjoint (occ3 w t₁ n) (occ3 w t₂ n)
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [occ3, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    exact hne (hv1.2.symm.trans hv2.2)

end OverlapCount

/-! ### Part 2: `best l ∅ = packing w F` -/

section BestPacking

private lemma best_eq_sup {n : ℕ} (l : List (Triple n)) (used : Finset (Fin n)) :
    best l used =
      ((l.toFinset.powerset.filter fun S =>
        positionDisjoint S ∧ ∀ v ∈ S, Disjoint (footprint v) used)).sup Finset.card := by
  induction l generalizing used with
  | nil =>
    simp only [best, List.toFinset_nil, Finset.powerset_empty]
    have hfilt : ({∅} : Finset (Finset (Triple n))).filter
        (fun S => positionDisjoint S ∧ ∀ v ∈ S, Disjoint (footprint v) used) = {∅} := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
      rintro rfl
      simp [positionDisjoint]
    rw [hfilt]
    simp
  | cons v rest ih =>
    simp only [best]
    split_ifs with hdisj
    · rw [ih used, ih (used ∪ footprint v)]
      apply le_antisymm
      · refine max_le ?_ ?_
        · apply Finset.sup_le
          intro S hS
          simp only [Finset.mem_filter, Finset.mem_powerset] at hS
          refine Finset.le_sup (f := Finset.card) ?_
          simp only [Finset.mem_filter, Finset.mem_powerset, List.toFinset_cons]
          exact ⟨Finset.Subset.trans hS.1 (Finset.subset_insert v rest.toFinset), hS.2⟩
        · have hle : ∀ S ∈ rest.toFinset.powerset.filter (fun S =>
              positionDisjoint S ∧ ∀ u ∈ S, Disjoint (footprint u) (used ∪ footprint v)),
              1 + S.card ≤ ((v :: rest).toFinset.powerset.filter fun T =>
                positionDisjoint T ∧ ∀ u ∈ T, Disjoint (footprint u) used).sup Finset.card := by
            intro S hS
            simp only [Finset.mem_filter, Finset.mem_powerset] at hS
            have hv_notin : v ∉ S := by
              intro hvin
              have hd := (Finset.disjoint_union_right.mp (hS.2.2 v hvin)).2
              have hne : (footprint v).Nonempty := ⟨v 0, Finset.mem_image_of_mem v (Finset.mem_univ 0)⟩
              rcases hne with ⟨x, hx⟩
              exact Finset.disjoint_left.mp hd hx hx
            have hcard : 1 + S.card = (insert v S).card := by
              rw [Finset.card_insert_of_notMem hv_notin]
              omega
            rw [hcard]
            refine Finset.le_sup (f := Finset.card) ?_
            simp only [Finset.mem_filter, Finset.mem_powerset, List.toFinset_cons]
            refine ⟨Finset.insert_subset_insert v hS.1, ?_, ?_⟩
            · intro a ha b hb hab i j
              rcases Finset.mem_insert.mp ha with rfl | haS <;>
                rcases Finset.mem_insert.mp hb with rfl | hbS
              · exact absurd rfl hab
              · have hd := (Finset.disjoint_union_right.mp (hS.2.2 b hbS)).2
                intro heq
                exact Finset.disjoint_left.mp hd (Finset.mem_image_of_mem b (Finset.mem_univ j))
                  (heq ▸ Finset.mem_image_of_mem a (Finset.mem_univ i))
              · have hd := (Finset.disjoint_union_right.mp (hS.2.2 a haS)).2
                intro heq
                exact Finset.disjoint_left.mp hd (Finset.mem_image_of_mem a (Finset.mem_univ i))
                  (heq ▸ Finset.mem_image_of_mem b (Finset.mem_univ j))
              · exact hS.2.1 a haS b hbS hab i j
            · intro u hu
              rcases Finset.mem_insert.mp hu with rfl | huS
              · exact hdisj
              · exact (Finset.disjoint_union_right.mp (hS.2.2 u huS)).1
          have hnonempty : (rest.toFinset.powerset.filter (fun S =>
              positionDisjoint S ∧ ∀ u ∈ S, Disjoint (footprint u) (used ∪ footprint v))).Nonempty := by
            refine ⟨∅, ?_⟩
            simp [positionDisjoint]
          rcases Finset.exists_mem_eq_sup _ hnonempty Finset.card with ⟨S, hS, hSeq⟩
          rw [hSeq]
          exact hle S hS
      · apply Finset.sup_le
        intro S hS
        simp only [Finset.mem_filter, Finset.mem_powerset, List.toFinset_cons] at hS
        by_cases hvS : v ∈ S
        · refine le_trans ?_ (le_max_right _ _)
          let S' := S.erase v
          have hS'card : S.card = 1 + S'.card := by
            have h : S'.card + 1 = S.card := Finset.card_erase_add_one hvS
            omega
          rw [hS'card]
          apply Nat.add_le_add_left
          refine Finset.le_sup (f := Finset.card) ?_
          simp only [Finset.mem_filter, Finset.mem_powerset]
          refine ⟨?_, ?_, ?_⟩
          · intro u hu
            have huS := Finset.mem_of_mem_erase hu
            have hne := Finset.ne_of_mem_erase hu
            rcases Finset.mem_insert.mp (hS.1 huS) with rfl | hrest
            · exact absurd rfl hne
            · exact hrest
          · intro a ha b hb hab i j
            exact hS.2.1 a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab i j
          · intro u hu
            rw [Finset.disjoint_union_right]
            refine ⟨hS.2.2 u (Finset.mem_of_mem_erase hu), ?_⟩
            rw [Finset.disjoint_left]
            intro x hxu hxv
            rcases Finset.mem_image.mp hxu with ⟨i, _, rfl⟩
            rcases Finset.mem_image.mp hxv with ⟨j, _, hj⟩
            exact hS.2.1 u (Finset.mem_of_mem_erase hu) v hvS (Finset.ne_of_mem_erase hu) i j hj.symm
        · refine le_trans ?_ (le_max_left _ _)
          refine Finset.le_sup (f := Finset.card) ?_
          simp only [Finset.mem_filter, Finset.mem_powerset]
          refine ⟨?_, hS.2⟩
          intro u hu
          rcases Finset.mem_insert.mp (hS.1 hu) with rfl | hrest
          · exact absurd hu hvS
          · exact hrest
    · rw [ih used]
      congr 1
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, List.toFinset_cons]
      constructor
      · rintro ⟨hsub, hpd, hd⟩
        exact ⟨Finset.Subset.trans hsub (Finset.subset_insert v rest.toFinset), hpd, hd⟩
      · rintro ⟨hsub, hpd, hd⟩
        refine ⟨?_, hpd, hd⟩
        intro u hu
        rcases Finset.mem_insert.mp (hsub hu) with rfl | hrest
        · exact absurd (hd u hu) hdisj
        · exact hrest

private lemma best_eq_packing (n : ℕ) (w : Fin n → Letter) (F : Finset Pattern)
    (l : List (Triple n)) (hl : l.toFinset = occurs w F) :
    best l ∅ = packing w F := by
  rw [best_eq_sup, hl]
  unfold packing
  congr 1
  ext S
  simp

end BestPacking

/-! ### Part 3a: Asymptotics of `overlapCount w F n / n^3` -/

section OverlapAsymptotics

private lemma letterFreq_eq_occ1 (w : ℕ → Letter) (n : ℕ) (a : Letter) :
    letterFreq w n a = ((Finset.univ.filter fun i : Fin n => w i.val = a).card : ℝ) / (n : ℝ) :=
  rfl

private def countUpTo (w : ℕ → Letter) (a : Letter) : ℕ → ℕ
  | 0 => 0
  | n + 1 => countUpTo w a n + if w n = a then 1 else 0

private lemma countUpTo_eq_card (w : ℕ → Letter) (a : Letter) (n : ℕ) :
    countUpTo w a n = (Finset.univ.filter fun i : Fin n => w i.val = a).card := by
  induction n with
  | zero => simp [countUpTo]
  | succ n ih =>
    have hsplit : (Finset.univ.filter fun i : Fin (n + 1) => w i.val = a) =
        (Finset.univ.filter fun i : Fin n => w i.val = a).map
          ⟨Fin.castSucc, Fin.castSucc_injective n⟩ ∪
        (if w n = a then {Fin.last n} else ∅) := by
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · by_cases hw : w n = a <;> simp [hw]
      · by_cases hw : w n = a <;> simp [hw, Fin.castSucc_ne_last]
    have hdisj : Disjoint ((Finset.univ.filter fun i : Fin n => w i.val = a).map
          ⟨Fin.castSucc, Fin.castSucc_injective n⟩)
        (if w n = a then {Fin.last n} else ∅) := by
      rw [Finset.disjoint_left]
      intro x hx hx2
      rcases Finset.mem_map.mp hx with ⟨j, _, rfl⟩
      split_ifs at hx2 with hw
      · simp [Fin.castSucc_ne_last] at hx2
      · simp at hx2
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map, countUpTo, ih]
    split_ifs <;> simp

private lemma scan_fst_eq_countUpTo (w : ℕ → Letter) (t : Pattern) (n : ℕ) :
    (scan w t n).1 = countUpTo w (t 0) n := by
  rw [(scan_spec w t n).1, countUpTo_eq_card]
  rfl

private lemma scan_snd_fst_eq_sum (w : ℕ → Letter) (t : Pattern) (n : ℕ) :
    ((scan w t n).2.1 : ℝ) = ∑ k ∈ Finset.range n, if w k = t 1 then ((scan w t k).1 : ℝ) else 0 := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    simp only [scan, Finset.sum_range_succ, Nat.cast_add, ih]
    split_ifs <;> simp

private lemma scan_snd_snd_eq_sum (w : ℕ → Letter) (t : Pattern) (n : ℕ) :
    ((scan w t n).2.2 : ℝ) = ∑ k ∈ Finset.range n, if w k = t 2 then ((scan w t k).2.1 : ℝ) else 0 := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    simp only [scan, Finset.sum_range_succ, Nat.cast_add, ih]
    split_ifs <;> simp

private lemma sum_by_parts_linear (g : ℕ → ℝ) (hg0 : g 0 = 0) (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℝ) * (g (k + 1) - g k) =
      (n : ℝ) * g n - ∑ k ∈ Finset.range n, g (k + 1) := by
  induction n with
  | zero => simp [hg0]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_by_parts_quad (g : ℕ → ℝ) (hg0 : g 0 = 0) (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 * (g (k + 1) - g k) =
      (n : ℝ) ^ 2 * g n - ∑ k ∈ Finset.range n, (2 * (k : ℝ) + 1) * g (k + 1) := by
  induction n with
  | zero => simp [hg0]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_range_linear_id (n : ℕ) :
    ∑ k ∈ Finset.range n, ((k : ℝ) + 1) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_range_quad_id (n : ℕ) :
    ∑ k ∈ Finset.range n, (2 * (k : ℝ) + 1) * ((k : ℝ) + 1) =
      (n : ℝ) * (4 * (n : ℝ) ^ 2 + 3 * (n : ℝ) - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_range_split (f : ℕ → ℝ) {K n : ℕ} (hKn : K ≤ n) :
    ∑ k ∈ Finset.range n, f k =
      (∑ k ∈ Finset.range K, f k) + ∑ k ∈ Finset.Ico K n, f k := by
  have hunion : Finset.range n = Finset.range K ∪ Finset.Ico K n := by
    ext k
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range K) (Finset.Ico K n) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2
    omega
  rw [hunion, Finset.sum_union hdisj]

private lemma tendsto_sum_range_linear_of_div {g : ℕ → ℝ} {M : ℝ}
    (hg : Tendsto (fun k : ℕ => g k / (k : ℝ)) atTop (𝓝 M)) :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, g (k + 1)) / (n : ℝ) ^ 2) atTop (𝓝 (M / 2)) := by
  rw [Metric.tendsto_atTop] at hg ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := hg (ε / 4) (by linarith)
  let C : ℝ := ∑ k ∈ Finset.range K, |g (k + 1) - M * ((k : ℝ) + 1)|
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have htail : ∀ k ≥ K, |g (k + 1) - M * ((k : ℝ) + 1)| ≤ (ε / 4) * ((k : ℝ) + 1) := by
    intro k hk
    have hdk := hK (k + 1) (by omega)
    rw [Real.dist_eq] at hdk
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hrew : g (k + 1) - M * ((k : ℝ) + 1) = (g (k + 1) / ((k + 1 : ℕ) : ℝ) - M) * ((k : ℝ) + 1) := by
      push_cast
      field_simp [ne_of_gt hpos]
    rw [hrew, abs_mul, abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_right (le_of_lt hdk) (le_of_lt hpos)
  obtain ⟨N, hN⟩ := exists_nat_gt (max (K : ℝ) ((4 * (C + |M| + 1)) / ε + 4))
  refine ⟨max N (max K 2), fun n hn => ?_⟩
  have hnK : K ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn2 : 2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_big : (4 * (C + |M| + 1)) / ε + 4 < (n : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hN (by exact_mod_cast hnN))
  have hsum_err : |∑ k ∈ Finset.range n, (g (k + 1) - M * ((k : ℝ) + 1))| ≤
      C + (ε / 4) * ((n : ℝ) * ((n : ℝ) + 1) / 2) := by
    have h1 : |∑ k ∈ Finset.range n, (g (k + 1) - M * ((k : ℝ) + 1))| ≤
        ∑ k ∈ Finset.range n, |g (k + 1) - M * ((k : ℝ) + 1)| := Finset.abs_sum_le_sum_abs _ _
    have hsplit : ∑ k ∈ Finset.range n, |g (k + 1) - M * ((k : ℝ) + 1)| =
        (∑ k ∈ Finset.range K, |g (k + 1) - M * ((k : ℝ) + 1)|) +
        ∑ k ∈ Finset.Ico K n, |g (k + 1) - M * ((k : ℝ) + 1)| :=
      sum_range_split _ hnK
    have hIco : ∑ k ∈ Finset.Ico K n, |g (k + 1) - M * ((k : ℝ) + 1)| ≤
        ∑ k ∈ Finset.range n, (ε / 4) * ((k : ℝ) + 1) := by
      calc ∑ k ∈ Finset.Ico K n, |g (k + 1) - M * ((k : ℝ) + 1)|
          ≤ ∑ k ∈ Finset.Ico K n, (ε / 4) * ((k : ℝ) + 1) :=
            Finset.sum_le_sum fun k hk => htail k (Finset.mem_Ico.mp hk).1
        _ ≤ ∑ k ∈ Finset.range n, (ε / 4) * ((k : ℝ) + 1) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro k hk; exact Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
            · intro k _ _; positivity
    rw [← Finset.mul_sum, sum_range_linear_id] at hIco
    linarith
  have hmain : (∑ k ∈ Finset.range n, g (k + 1)) / (n : ℝ) ^ 2 - M / 2 =
      (∑ k ∈ Finset.range n, (g (k + 1) - M * ((k : ℝ) + 1))) / (n : ℝ) ^ 2 + M / (2 * (n : ℝ)) := by
    have hsub : ∑ k ∈ Finset.range n, (g (k + 1) - M * ((k : ℝ) + 1)) =
        (∑ k ∈ Finset.range n, g (k + 1)) - M * ((n : ℝ) * ((n : ℝ) + 1) / 2) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_range_linear_id]
    rw [hsub]
    field_simp [ne_of_gt hn_pos]
    ring
  rw [Real.dist_eq, hmain]
  have htri := abs_add_le
    ((∑ k ∈ Finset.range n, (g (k + 1) - M * ((k : ℝ) + 1))) / (n : ℝ) ^ 2) (M / (2 * (n : ℝ)))
  have hterm1 : |(∑ k ∈ Finset.range n, (g (k + 1) - M * ((k : ℝ) + 1))) / (n : ℝ) ^ 2| ≤
      (C + (ε / 4) * ((n : ℝ) * ((n : ℝ) + 1) / 2)) / (n : ℝ) ^ 2 := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos hn_pos)]
    exact div_le_div_of_nonneg_right hsum_err (sq_nonneg _)
  have hterm2 : |M / (2 * (n : ℝ))| = |M| / (2 * (n : ℝ)) := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ))]
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hC_bd : C / (n : ℝ) ^ 2 ≤ C / (n : ℝ) := by
    apply div_le_div_of_nonneg_left hC_nn hn_pos
    nlinarith
  have hM_bd : |M| / (2 * (n : ℝ)) ≤ |M| / (n : ℝ) := by
    apply div_le_div_of_nonneg_left (abs_nonneg M) hn_pos
    linarith
  have hCM : (C + |M|) / (n : ℝ) < ε / 4 := by
    rw [div_lt_iff₀ hn_pos]
    have h1 : 4 * (C + |M| + 1) < ε * (n : ℝ) := by
      have := (div_lt_iff₀ hε).mp (by linarith : (4 * (C + |M| + 1)) / ε < (n : ℝ))
      linarith
    linarith
  have hfrac : (ε / 4) * ((n : ℝ) * ((n : ℝ) + 1) / 2) / (n : ℝ) ^ 2 ≤ ε / 4 := by
    have h1 : ((n : ℝ) * ((n : ℝ) + 1) / 2) / (n : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos hn_pos)]
      nlinarith
    calc (ε / 4) * ((n : ℝ) * ((n : ℝ) + 1) / 2) / (n : ℝ) ^ 2
        = (ε / 4) * (((n : ℝ) * ((n : ℝ) + 1) / 2) / (n : ℝ) ^ 2) := by ring
      _ ≤ (ε / 4) * 1 := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = ε / 4 := by ring
  have hsum_split : (C + (ε / 4) * ((n : ℝ) * ((n : ℝ) + 1) / 2)) / (n : ℝ) ^ 2 =
      C / (n : ℝ) ^ 2 + (ε / 4) * ((n : ℝ) * ((n : ℝ) + 1) / 2) / (n : ℝ) ^ 2 := by ring
  have hCM_split : (C + |M|) / (n : ℝ) = C / (n : ℝ) + |M| / (n : ℝ) := by ring
  linarith

private lemma tendsto_sum_range_quad_of_div {g : ℕ → ℝ} {M : ℝ}
    (hg : Tendsto (fun k : ℕ => g k / (k : ℝ)) atTop (𝓝 M)) :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, (2 * (k : ℝ) + 1) * g (k + 1)) / (n : ℝ) ^ 3)
      atTop (𝓝 (2 * M / 3)) := by
  rw [Metric.tendsto_atTop] at hg ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := hg (ε / 8) (by linarith)
  let C : ℝ := ∑ k ∈ Finset.range K, (2 * (k : ℝ) + 1) * |g (k + 1) - M * ((k : ℝ) + 1)|
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (abs_nonneg _)
  have htail : ∀ k ≥ K, |g (k + 1) - M * ((k : ℝ) + 1)| ≤ (ε / 8) * ((k : ℝ) + 1) := by
    intro k hk
    have hdk := hK (k + 1) (by omega)
    rw [Real.dist_eq] at hdk
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hrew : g (k + 1) - M * ((k : ℝ) + 1) = (g (k + 1) / ((k + 1 : ℕ) : ℝ) - M) * ((k : ℝ) + 1) := by
      push_cast
      field_simp [ne_of_gt hpos]
    rw [hrew, abs_mul, abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_right (le_of_lt hdk) (le_of_lt hpos)
  obtain ⟨N, hN⟩ := exists_nat_gt (max (K : ℝ) ((8 * (C + |M| + 1)) / ε + 4))
  refine ⟨max N (max K 2), fun n hn => ?_⟩
  have hnK : K ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn2 : 2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hn_big : (8 * (C + |M| + 1)) / ε + 4 < (n : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hN (by exact_mod_cast hnN))
  have hsum_err : |∑ k ∈ Finset.range n, (2 * (k : ℝ) + 1) * (g (k + 1) - M * ((k : ℝ) + 1))| ≤
      C + (ε / 8) * ((n : ℝ) * (4 * (n : ℝ) ^ 2 + 3 * (n : ℝ) - 1) / 6) := by
    have h1 : |∑ k ∈ Finset.range n, (2 * (k : ℝ) + 1) * (g (k + 1) - M * ((k : ℝ) + 1))| ≤
        ∑ k ∈ Finset.range n, |(2 * (k : ℝ) + 1) * (g (k + 1) - M * ((k : ℝ) + 1))| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ k ∈ Finset.range n, |(2 * (k : ℝ) + 1) * (g (k + 1) - M * ((k : ℝ) + 1))| =
        ∑ k ∈ Finset.range n, (2 * (k : ℝ) + 1) * |g (k + 1) - M * ((k : ℝ) + 1)| := by
      apply Finset.sum_congr rfl
      intro k _
      rw [abs_mul, abs_of_pos (by positivity)]
    have hsplit : ∑ k ∈ Finset.range n, (2 * (k : ℝ) + 1) * |g (k + 1) - M * ((k : ℝ) + 1)| =
        C + ∑ k ∈ Finset.Ico K n, (2 * (k : ℝ) + 1) * |g (k + 1) - M * ((k : ℝ) + 1)| :=
      sum_range_split _ hnK
    have hIco : ∑ k ∈ Finset.Ico K n, (2 * (k : ℝ) + 1) * |g (k + 1) - M * ((k : ℝ) + 1)| ≤
        ∑ k ∈ Finset.range n, (ε / 8) * ((2 * (k : ℝ) + 1) * ((k : ℝ) + 1)) := by
      calc ∑ k ∈ Finset.Ico K n, (2 * (k : ℝ) + 1) * |g (k + 1) - M * ((k : ℝ) + 1)|
          ≤ ∑ k ∈ Finset.Ico K n, (ε / 8) * ((2 * (k : ℝ) + 1) * ((k : ℝ) + 1)) := by
            apply Finset.sum_le_sum
            intro k hk
            have hk' := htail k (Finset.mem_Ico.mp hk).1
            have hnn : (0 : ℝ) ≤ 2 * (k : ℝ) + 1 := by positivity
            calc (2 * (k : ℝ) + 1) * |g (k + 1) - M * ((k : ℝ) + 1)|
                ≤ (2 * (k : ℝ) + 1) * ((ε / 8) * ((k : ℝ) + 1)) := mul_le_mul_of_nonneg_left hk' hnn
              _ = (ε / 8) * ((2 * (k : ℝ) + 1) * ((k : ℝ) + 1)) := by ring
        _ ≤ ∑ k ∈ Finset.range n, (ε / 8) * ((2 * (k : ℝ) + 1) * ((k : ℝ) + 1)) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro k hk; exact Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
            · intro k _ _; positivity
    rw [← Finset.mul_sum, sum_range_quad_id] at hIco
    linarith
  have hmain : (∑ k ∈ Finset.range n, (2 * (k : ℝ) + 1) * g (k + 1)) / (n : ℝ) ^ 3 - 2 * M / 3 =
      (∑ k ∈ Finset.range n, (2 * (k : ℝ) + 1) * (g (k + 1) - M * ((k : ℝ) + 1))) / (n : ℝ) ^ 3 +
      M * (3 * (n : ℝ) - 1) / (6 * (n : ℝ) ^ 2) := by
    have hsub : ∑ k ∈ Finset.range n, (2 * (k : ℝ) + 1) * (g (k + 1) - M * ((k : ℝ) + 1)) =
        (∑ k ∈ Finset.range n, (2 * (k : ℝ) + 1) * g (k + 1)) -
        M * ((n : ℝ) * (4 * (n : ℝ) ^ 2 + 3 * (n : ℝ) - 1) / 6) := by
      have hrw : ∀ k : ℕ, (2 * (k : ℝ) + 1) * (g (k + 1) - M * ((k : ℝ) + 1)) =
          (2 * (k : ℝ) + 1) * g (k + 1) - M * ((2 * (k : ℝ) + 1) * ((k : ℝ) + 1)) := fun k => by ring
      simp_rw [hrw]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_range_quad_id]
    rw [hsub]
    field_simp [ne_of_gt hn_pos]
    ring
  rw [Real.dist_eq, hmain]
  have htri := abs_add_le
    ((∑ k ∈ Finset.range n, (2 * (k : ℝ) + 1) * (g (k + 1) - M * ((k : ℝ) + 1))) / (n : ℝ) ^ 3)
    (M * (3 * (n : ℝ) - 1) / (6 * (n : ℝ) ^ 2))
  have hterm1 : |(∑ k ∈ Finset.range n, (2 * (k : ℝ) + 1) * (g (k + 1) - M * ((k : ℝ) + 1))) / (n : ℝ) ^ 3| ≤
      (C + (ε / 8) * ((n : ℝ) * (4 * (n : ℝ) ^ 2 + 3 * (n : ℝ) - 1) / 6)) / (n : ℝ) ^ 3 := by
    rw [abs_div, abs_of_pos (pow_pos hn_pos 3)]
    exact div_le_div_of_nonneg_right hsum_err (by positivity)
  have hterm2 : |M * (3 * (n : ℝ) - 1) / (6 * (n : ℝ) ^ 2)| ≤ |M| / (n : ℝ) := by
    rw [abs_div, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 3 * (n : ℝ) - 1),
        abs_of_pos (by positivity : (0 : ℝ) < 6 * (n : ℝ) ^ 2)]
    rw [div_le_div_iff₀ (by positivity) hn_pos]
    have hnn : 0 ≤ |M| := abs_nonneg M
    nlinarith
  have hC_bd : C / (n : ℝ) ^ 3 ≤ C / (n : ℝ) := by
    apply div_le_div_of_nonneg_left hC_nn hn_pos
    nlinarith
  have hCM : (C + |M|) / (n : ℝ) < ε / 8 := by
    rw [div_lt_iff₀ hn_pos]
    have h1 : 8 * (C + |M| + 1) < ε * (n : ℝ) := by
      have := (div_lt_iff₀ hε).mp (by linarith : (8 * (C + |M| + 1)) / ε < (n : ℝ))
      linarith
    linarith
  have hfrac : (ε / 8) * ((n : ℝ) * (4 * (n : ℝ) ^ 2 + 3 * (n : ℝ) - 1) / 6) / (n : ℝ) ^ 3 ≤ ε / 4 := by
    have h1 : ((n : ℝ) * (4 * (n : ℝ) ^ 2 + 3 * (n : ℝ) - 1) / 6) / (n : ℝ) ^ 3 ≤ 2 := by
      rw [div_le_iff₀ (pow_pos hn_pos 3)]
      nlinarith
    calc (ε / 8) * ((n : ℝ) * (4 * (n : ℝ) ^ 2 + 3 * (n : ℝ) - 1) / 6) / (n : ℝ) ^ 3
        = (ε / 8) * (((n : ℝ) * (4 * (n : ℝ) ^ 2 + 3 * (n : ℝ) - 1) / 6) / (n : ℝ) ^ 3) := by ring
      _ ≤ (ε / 8) * 2 := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = ε / 4 := by ring
  have hsum_split : (C + (ε / 8) * ((n : ℝ) * (4 * (n : ℝ) ^ 2 + 3 * (n : ℝ) - 1) / 6)) / (n : ℝ) ^ 3 =
      C / (n : ℝ) ^ 3 + (ε / 8) * ((n : ℝ) * (4 * (n : ℝ) ^ 2 + 3 * (n : ℝ) - 1) / 6) / (n : ℝ) ^ 3 := by ring
  have hCM_split : (C + |M|) / (n : ℝ) = C / (n : ℝ) + |M| / (n : ℝ) := by ring
  linarith

private lemma tendsto_sum_indicator_error {f : ℕ → ℝ} {L : ℝ} {d : ℕ}
    (hd : 1 ≤ d) (hf : Tendsto (fun k : ℕ => f k / (k : ℝ) ^ d) atTop (𝓝 L))
    (P : ℕ → Prop) :
    Tendsto (fun n : ℕ =>
        (∑ k ∈ Finset.range n, if P k then f k - L * (k : ℝ) ^ d else 0) / (n : ℝ) ^ (d + 1))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hf ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := hf (ε / 2) (by linarith)
  let C : ℝ := ∑ k ∈ Finset.range K, |f k - L * (k : ℝ) ^ d|
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have htail : ∀ k ≥ K, 1 ≤ k → |f k - L * (k : ℝ) ^ d| ≤ (ε / 2) * (k : ℝ) ^ d := by
    intro k hk hk1
    have hdk := hK k hk
    rw [Real.dist_eq] at hdk
    have hpos : (0 : ℝ) < (k : ℝ) ^ d := pow_pos (by exact_mod_cast hk1) d
    have hrew : f k - L * (k : ℝ) ^ d = (f k / (k : ℝ) ^ d - L) * (k : ℝ) ^ d := by
      field_simp [ne_of_gt hpos]
    rw [hrew, abs_mul, abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_right (le_of_lt hdk) (le_of_lt hpos)
  let K' := max K 1
  let C' : ℝ := ∑ k ∈ Finset.range K', |f k - L * (k : ℝ) ^ d|
  have hC'_nn : 0 ≤ C' := Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨N, hN⟩ := exists_nat_gt (max (K' : ℝ) ((2 * (C' + 1)) / ε + 2))
  refine ⟨max N (max K' 1), fun n hn => ?_⟩
  have hnK' : K' ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn1 : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn_big : (2 * (C' + 1)) / ε + 2 < (n : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hN (by exact_mod_cast hnN))
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (pow_pos hn_pos (d + 1))]
  have hsum : |∑ k ∈ Finset.range n, if P k then f k - L * (k : ℝ) ^ d else 0| ≤
      C' + (ε / 2) * (n : ℝ) ^ (d + 1) := by
    have h1 := Finset.abs_sum_le_sum_abs (fun k => if P k then f k - L * (k : ℝ) ^ d else 0)
      (Finset.range n)
    have h2 : ∑ k ∈ Finset.range n, |if P k then f k - L * (k : ℝ) ^ d else 0| ≤
        ∑ k ∈ Finset.range n, |f k - L * (k : ℝ) ^ d| := by
      apply Finset.sum_le_sum
      intro k _
      split_ifs <;> simp [abs_nonneg]
    have hsplit : ∑ k ∈ Finset.range n, |f k - L * (k : ℝ) ^ d| =
        C' + ∑ k ∈ Finset.Ico K' n, |f k - L * (k : ℝ) ^ d| :=
      sum_range_split _ hnK'
    have hIco : ∑ k ∈ Finset.Ico K' n, |f k - L * (k : ℝ) ^ d| ≤
        (ε / 2) * (n : ℝ) ^ (d + 1) := by
      calc ∑ k ∈ Finset.Ico K' n, |f k - L * (k : ℝ) ^ d|
          ≤ ∑ k ∈ Finset.Ico K' n, (ε / 2) * (n : ℝ) ^ d := by
            apply Finset.sum_le_sum
            intro k hk
            have hk_lo := (Finset.mem_Ico.mp hk).1
            have hk_hi := (Finset.mem_Ico.mp hk).2
            have hk_geK : K ≤ k := le_trans (le_max_left _ _) hk_lo
            have hk_ge1 : 1 ≤ k := le_trans (le_max_right _ _) hk_lo
            calc |f k - L * (k : ℝ) ^ d|
                ≤ (ε / 2) * (k : ℝ) ^ d := htail k hk_geK hk_ge1
              _ ≤ (ε / 2) * (n : ℝ) ^ d := by
                  apply mul_le_mul_of_nonneg_left _ (by linarith)
                  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast le_of_lt hk_hi) d
        _ ≤ ∑ _k ∈ Finset.range n, (ε / 2) * (n : ℝ) ^ d := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro k hk; exact Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
            · intro k _ _; positivity
        _ = (n : ℝ) * ((ε / 2) * (n : ℝ) ^ d) := by simp
        _ = (ε / 2) * (n : ℝ) ^ (d + 1) := by rw [pow_succ]; ring
    linarith
  have hC'_bd : C' / (n : ℝ) ^ (d + 1) ≤ C' / (n : ℝ) := by
    apply div_le_div_of_nonneg_left hC'_nn hn_pos
    calc (n : ℝ) = (n : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (n : ℝ) ^ (d + 1) := pow_le_pow_right₀ hn_ge1 (by omega)
  have hC'_lt : C' / (n : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hn_pos]
    have h1 : 2 * (C' + 1) < ε * (n : ℝ) := by
      have := (div_lt_iff₀ hε).mp (by linarith : (2 * (C' + 1)) / ε < (n : ℝ))
      linarith
    linarith
  calc |∑ k ∈ Finset.range n, if P k then f k - L * (k : ℝ) ^ d else 0| / (n : ℝ) ^ (d + 1)
      ≤ (C' + (ε / 2) * (n : ℝ) ^ (d + 1)) / (n : ℝ) ^ (d + 1) :=
        div_le_div_of_nonneg_right hsum (by positivity)
    _ = C' / (n : ℝ) ^ (d + 1) + ε / 2 := by
        field_simp [ne_of_gt (pow_pos hn_pos (d + 1))]
    _ < ε := by linarith

private lemma tendsto_scan_snd_fst {w : ℕ → Letter} {p : Letter → ℝ} (hfreq : Freq w p) (t : Pattern) :
    Tendsto (fun n : ℕ => ((scan w t n).2.1 : ℝ) / (n : ℝ) ^ 2) atTop
      (𝓝 (p (t 0) * p (t 1) / 2)) := by
  have hf0 : Tendsto (fun k : ℕ => ((scan w t k).1 : ℝ) / (k : ℝ) ^ 1) atTop (𝓝 (p (t 0))) := by
    have h := hfreq (t 0)
    refine h.congr fun k => ?_
    rw [pow_one, letterFreq_eq_occ1, scan_fst_eq_countUpTo, countUpTo_eq_card]
  have hf1 : Tendsto (fun k : ℕ => (countUpTo w (t 1) k : ℝ) / (k : ℝ)) atTop (𝓝 (p (t 1))) := by
    have h := hfreq (t 1)
    refine h.congr fun k => ?_
    rw [letterFreq_eq_occ1, countUpTo_eq_card]
  have herr := tendsto_sum_indicator_error (d := 1) le_rfl hf0 (fun k => w k = t 1)
  have hmain : Tendsto (fun n : ℕ =>
      (∑ k ∈ Finset.range n, if w k = t 1 then p (t 0) * (k : ℝ) ^ 1 else 0) / (n : ℝ) ^ 2)
      atTop (𝓝 (p (t 0) * p (t 1) / 2)) := by
    have hs1 : Tendsto (fun n : ℕ =>
        ((n : ℝ) * (countUpTo w (t 1) n : ℝ) -
          ∑ k ∈ Finset.range n, (countUpTo w (t 1) (k + 1) : ℝ)) / (n : ℝ) ^ 2)
        atTop (𝓝 (p (t 1) - p (t 1) / 2)) := by
      have hterm1 : Tendsto (fun n : ℕ => ((n : ℝ) * (countUpTo w (t 1) n : ℝ)) / (n : ℝ) ^ 2)
          atTop (𝓝 (p (t 1))) := by
        refine hf1.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hne : (n : ℝ) ≠ 0 := by positivity
        field_simp [hne]
      have hterm2 := tendsto_sum_range_linear_of_div hf1
      have hsub := hterm1.sub hterm2
      refine hsub.congr fun n => ?_
      ring
    have hs2 := hs1.const_mul (p (t 0))
    have hlim : p (t 0) * (p (t 1) - p (t 1) / 2) = p (t 0) * p (t 1) / 2 := by ring
    rw [hlim] at hs2
    refine hs2.congr fun n => ?_
    have hstep : ∑ k ∈ Finset.range n, (if w k = t 1 then p (t 0) * (k : ℝ) ^ 1 else 0) =
        p (t 0) * ∑ k ∈ Finset.range n, (k : ℝ) * ((countUpTo w (t 1) (k + 1) : ℝ) - (countUpTo w (t 1) k : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp only [countUpTo, Nat.cast_add, pow_one]
      split_ifs <;> ring
    rw [hstep, sum_by_parts_linear (fun k => (countUpTo w (t 1) k : ℝ)) (by simp [countUpTo])]
    ring
  have hadd := herr.add hmain
  rw [zero_add] at hadd
  refine hadd.congr fun n => ?_
  rw [scan_snd_fst_eq_sum]
  rw [show (1 + 1 : ℕ) = 2 by rfl, ← add_div]
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> ring

private lemma tendsto_scan_snd_snd {w : ℕ → Letter} {p : Letter → ℝ} (hfreq : Freq w p) (t : Pattern) :
    Tendsto (fun n : ℕ => ((scan w t n).2.2 : ℝ) / (n : ℝ) ^ 3) atTop
      (𝓝 (p (t 0) * p (t 1) * p (t 2) / 6)) := by
  have hf12 := tendsto_scan_snd_fst hfreq t
  have hf2 : Tendsto (fun k : ℕ => (countUpTo w (t 2) k : ℝ) / (k : ℝ)) atTop (𝓝 (p (t 2))) := by
    have h := hfreq (t 2)
    refine h.congr fun k => ?_
    rw [letterFreq_eq_occ1, countUpTo_eq_card]
  have herr := tendsto_sum_indicator_error (d := 2) (by omega) hf12 (fun k => w k = t 2)
  have hmain : Tendsto (fun n : ℕ =>
      (∑ k ∈ Finset.range n, if w k = t 2 then (p (t 0) * p (t 1) / 2) * (k : ℝ) ^ 2 else 0) / (n : ℝ) ^ 3)
      atTop (𝓝 (p (t 0) * p (t 1) * p (t 2) / 6)) := by
    have hs1 : Tendsto (fun n : ℕ =>
        ((n : ℝ) ^ 2 * (countUpTo w (t 2) n : ℝ) -
          ∑ k ∈ Finset.range n, (2 * (k : ℝ) + 1) * (countUpTo w (t 2) (k + 1) : ℝ)) / (n : ℝ) ^ 3)
        atTop (𝓝 (p (t 2) - 2 * p (t 2) / 3)) := by
      have hterm1 : Tendsto (fun n : ℕ => ((n : ℝ) ^ 2 * (countUpTo w (t 2) n : ℝ)) / (n : ℝ) ^ 3)
          atTop (𝓝 (p (t 2))) := by
        refine hf2.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hne : (n : ℝ) ≠ 0 := by positivity
        field_simp [hne]
      have hterm2 := tendsto_sum_range_quad_of_div hf2
      have hsub := hterm1.sub hterm2
      refine hsub.congr fun n => ?_
      ring
    have hs2 := hs1.const_mul (p (t 0) * p (t 1) / 2)
    have hlim : p (t 0) * p (t 1) / 2 * (p (t 2) - 2 * p (t 2) / 3) =
        p (t 0) * p (t 1) * p (t 2) / 6 := by ring
    rw [hlim] at hs2
    refine hs2.congr fun n => ?_
    have hstep : ∑ k ∈ Finset.range n, (if w k = t 2 then (p (t 0) * p (t 1) / 2) * (k : ℝ) ^ 2 else 0) =
        (p (t 0) * p (t 1) / 2) *
        ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 * ((countUpTo w (t 2) (k + 1) : ℝ) - (countUpTo w (t 2) k : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp only [countUpTo, Nat.cast_add]
      split_ifs <;> ring
    rw [hstep, sum_by_parts_quad (fun k => (countUpTo w (t 2) k : ℝ)) (by simp [countUpTo])]
    ring
  have hadd := herr.add hmain
  rw [zero_add] at hadd
  refine hadd.congr fun n => ?_
  rw [scan_snd_snd_eq_sum]
  rw [show (2 + 1 : ℕ) = 3 by rfl, ← add_div]
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> ring

private lemma tendsto_overlapCount {w : ℕ → Letter} {p : Letter → ℝ} (hfreq : Freq w p)
    (F : Finset Pattern) :
    Tendsto (fun n : ℕ => (overlapCount w F n : ℝ) / (n : ℝ) ^ 3) atTop
      (𝓝 ((∑ t ∈ F, p (t 0) * p (t 1) * p (t 2)) / 6)) := by
  have hsum : Tendsto (fun n : ℕ => ∑ t ∈ F, ((scan w t n).2.2 : ℝ) / (n : ℝ) ^ 3) atTop
      (𝓝 (∑ t ∈ F, p (t 0) * p (t 1) * p (t 2) / 6)) :=
    tendsto_finsetSum F fun t _ => tendsto_scan_snd_snd hfreq t
  have hlim_eq : ∑ t ∈ F, p (t 0) * p (t 1) * p (t 2) / 6 =
      (∑ t ∈ F, p (t 0) * p (t 1) * p (t 2)) / 6 := by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  rw [hlim_eq] at hsum
  refine hsum.congr fun n => ?_
  unfold overlapCount
  rw [Nat.cast_sum]
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]

end OverlapAsymptotics

/-! ### Part 3b: Packing LP optimum and asymptotic limit -/

section PackingLimit

private lemma freq_nonneg {w : ℕ → Letter} {p : Letter → ℝ} (hfreq : Freq w p) (a : Letter) :
    0 ≤ p a := by
  exact ge_of_tendsto' (hfreq a) fun n => by
    unfold letterFreq
    positivity

private lemma freq_le_one {w : ℕ → Letter} {p : Letter → ℝ} (hfreq : Freq w p) (a : Letter) :
    p a ≤ 1 := by
  refine le_of_tendsto (hfreq a) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  unfold letterFreq
  rw [div_le_one (by positivity)]
  have hle : (Finset.univ.filter fun i : Fin n => w i.val = a).card ≤ Fintype.card (Fin n) :=
    Finset.card_le_univ _
  simpa using hle

private lemma multiplicity_self_pos (t : Pattern) (j : Fin 3) : 1 ≤ multiplicity t (t j) := by
  unfold multiplicity
  exact Finset.card_pos.mpr ⟨j, by simp⟩

private lemma exists_isGreatest_objectives {w : ℕ → Letter} {p : Letter → ℝ} (hfreq : Freq w p)
    (F : Finset Pattern) :
    ∃ R, IsGreatest (objectives F p) R := by
  let K : Set (Pattern → ℝ) :=
    {x | feasible F p x ∧ ∀ t, t ∉ F → x t = 0}
  have hK_ne : K.Nonempty := by
    refine ⟨0, ⟨fun _ _ => le_rfl, fun a => ?_⟩, fun _ _ => rfl⟩
    simp [freq_nonneg hfreq a]
  have hK_sub : K ⊆ Set.univ.pi fun _ : Pattern => Set.Icc (0 : ℝ) 1 := by
    intro x hx t _
    by_cases ht : t ∈ F
    · refine ⟨hx.1.1 t ht, ?_⟩
      have hmult : (1 : ℝ) ≤ (multiplicity t (t 0) : ℝ) := by
        exact_mod_cast multiplicity_self_pos t 0
      have hterm : x t ≤ (multiplicity t (t 0) : ℝ) * x t := by
        nlinarith [hx.1.1 t ht]
      have hsum_le : (multiplicity t (t 0) : ℝ) * x t ≤
          ∑ s ∈ F, (multiplicity s (t 0) : ℝ) * x s := by
        exact Finset.single_le_sum (f := fun s => (multiplicity s (t 0) : ℝ) * x s)
          (fun s hs => mul_nonneg (Nat.cast_nonneg _) (hx.1.1 s hs)) ht
      linarith [hx.1.2 (t 0), freq_le_one hfreq (t 0)]
    · rw [hx.2 t ht]
      exact ⟨le_rfl, zero_le_one⟩
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {x : Pattern → ℝ | ∀ t ∈ F, 0 ≤ x t} := by
      have heq : {x : Pattern → ℝ | ∀ t ∈ F, 0 ≤ x t} = ⋂ t ∈ F, {x : Pattern → ℝ | 0 ≤ x t} := by
        ext x; simp
      rw [heq]
      exact isClosed_biInter fun t _ => isClosed_le continuous_const (continuous_apply t)
    have h2 : IsClosed {x : Pattern → ℝ | ∀ a : Letter, ∑ t ∈ F, (multiplicity t a : ℝ) * x t ≤ p a} := by
      have heq : {x : Pattern → ℝ | ∀ a : Letter, ∑ t ∈ F, (multiplicity t a : ℝ) * x t ≤ p a} =
          ⋂ a : Letter, {x : Pattern → ℝ | ∑ t ∈ F, (multiplicity t a : ℝ) * x t ≤ p a} := by
        ext x; simp
      rw [heq]
      exact isClosed_iInter fun a => isClosed_le
        (continuous_finsetSum F fun t _ => continuous_const.mul (continuous_apply t))
        continuous_const
    have h3 : IsClosed {x : Pattern → ℝ | ∀ t, t ∉ F → x t = 0} := by
      have heq : {x : Pattern → ℝ | ∀ t, t ∉ F → x t = 0} =
          ⋂ t : Pattern, ⋂ (_ : t ∉ F), {x : Pattern → ℝ | x t = 0} := by
        ext x; simp
      rw [heq]
      exact isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_eq (continuous_apply t) continuous_const
    exact (h1.inter h2).inter h3
  have hK_compact : IsCompact K :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hK_closed hK_sub
  have hcont : ContinuousOn (fun x : Pattern → ℝ => ∑ t ∈ F, x t) K :=
    (continuous_finsetSum F fun t _ => continuous_apply t).continuousOn
  obtain ⟨x₀, hx₀K, hx₀max⟩ := hK_compact.exists_isMaxOn hK_ne hcont
  refine ⟨∑ t ∈ F, x₀ t, ⟨x₀, hx₀K.1, rfl⟩, ?_⟩
  rintro r ⟨x, hx, rfl⟩
  let x' : Pattern → ℝ := fun t => if t ∈ F then x t else 0
  have hx'K : x' ∈ K := by
    refine ⟨⟨fun t ht => by simpa [x', ht] using hx.1 t ht, fun a => ?_⟩, fun t ht => by simp [x', ht]⟩
    have hsum : ∑ t ∈ F, (multiplicity t a : ℝ) * x' t = ∑ t ∈ F, (multiplicity t a : ℝ) * x t :=
      Finset.sum_congr rfl fun t ht => by simp [x', ht]
    rw [hsum]
    exact hx.2 a
  have hval : ∑ t ∈ F, x' t = ∑ t ∈ F, x t :=
    Finset.sum_congr rfl fun t ht => by simp [x', ht]
  rw [← hval]
  exact hx₀max hx'K

private lemma packing_capacity_bound {n : ℕ} (w : Fin n → Letter) (F : Finset Pattern)
    (S : Finset (Triple n)) (hSsub : S ⊆ occurs w F) (hSdisj : positionDisjoint S) (a : Letter) :
    ∑ t ∈ F, multiplicity t a * (S.filter fun v => w ∘ v = t).card ≤
      (Finset.univ.filter fun i : Fin n => w i = a).card := by
  let cell (v : Triple n) : Finset (Fin n) :=
    (Finset.univ.filter fun j : Fin 3 => (w ∘ v) j = a).image v
  have hcell_card : ∀ v ∈ S, (cell v).card = multiplicity (w ∘ v) a := by
    intro v hv
    have hsm : StrictMono v := (Finset.mem_filter.mp (hSsub hv)).2.1
    rw [Finset.card_image_of_injective _ hsm.injective]
    rfl
  have hcell_disj : (S : Set (Triple n)).PairwiseDisjoint cell := by
    intro u hu v hv huv
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxu hxv
    rcases Finset.mem_image.mp hxu with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hxv with ⟨j, _, hj⟩
    exact hSdisj u hu v hv huv i j hj.symm
  have hcell_sub : S.biUnion cell ⊆ Finset.univ.filter fun i : Fin n => w i = a := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨v, _, hxv⟩
    rcases Finset.mem_image.mp hxv with ⟨j, hj, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj
  have hcard1 := Finset.card_le_card hcell_sub
  rw [Finset.card_biUnion hcell_disj] at hcard1
  have hsum_eq : ∑ v ∈ S, (cell v).card =
      ∑ t ∈ F, multiplicity t a * (S.filter fun v => w ∘ v = t).card := by
    have hmaps : ∀ v ∈ S, w ∘ v ∈ F := fun v hv => (Finset.mem_filter.mp (hSsub hv)).2.2
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_congr rfl
    intro t _
    have hconst : ∀ v ∈ S.filter (fun v => w ∘ v = t), (cell v).card = multiplicity t a := by
      intro v hv
      rw [hcell_card v (Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

private lemma packing_upper_bound {w : ℕ → Letter} {p : Letter → ℝ} (hfreq : Freq w p)
    (F : Finset Pattern) {R : ℝ} (hR : IsGreatest (objectives F p) R) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (packing (wordPrefix w n) F : ℝ) / (n : ℝ) ≤ R + ε := by
  intro ε hε
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  have hex : ∀ m : ℕ, ∃ n ≥ max m 1, R + ε < (packing (wordPrefix w n) F : ℝ) / (n : ℝ) := by
    intro m
    have hfreq' := Filter.frequently_atTop.mp hnot (max m 1)
    rcases hfreq' with ⟨n, hn, hlt⟩
    exact ⟨n, hn, not_le.mp hlt⟩
  let seq : ℕ → ℕ := Nat.rec (hex 0).choose fun k prev => (hex (prev + 1)).choose
  have hseq_strict : StrictMono seq := strictMono_nat_of_lt_succ fun k => by
    have hspec := (hex (seq k + 1)).choose_spec.1
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_left _ _) hspec)
  have hseq_pos : ∀ k, 1 ≤ seq k := fun k => by
    cases k with
    | zero => exact le_trans (le_max_right _ _) (hex 0).choose_spec.1
    | succ k => exact le_trans (le_max_right _ _) (hex (seq k + 1)).choose_spec.1
  have hseq_succ : ∀ k, seq (k + 1) = (hex (seq k + 1)).choose := fun _ => rfl
  have hseq_gt : ∀ k, R + ε < (packing (wordPrefix w (seq k)) F : ℝ) / (Nat.cast (seq k) : ℝ) := fun k => by
    cases k with
    | zero => exact (hex 0).choose_spec.2
    | succ k =>
      rw [hseq_succ]
      exact (hex (seq k + 1)).choose_spec.2
  -- For each k, pick a maximizing position-disjoint packing S_k
  have hpack_ex : ∀ k, ∃ S : Finset (Triple (seq k)),
      S ⊆ occurs (wordPrefix w (seq k)) F ∧ positionDisjoint S ∧
      S.card = packing (wordPrefix w (seq k)) F := by
    intro k
    have hne : ((occurs (wordPrefix w (seq k)) F).powerset.filter positionDisjoint).Nonempty :=
      ⟨∅, by simp [positionDisjoint]⟩
    obtain ⟨S, hS, hSeq⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS
    exact ⟨S, hS.1, hS.2, hSeq.symm⟩
  let S : (k : ℕ) → Finset (Triple (seq k)) := fun k => (hpack_ex k).choose
  let y : ℕ → Pattern → ℝ := fun k t =>
    if t ∈ F then
      (((S k).filter fun v => wordPrefix w (seq k) ∘ v = t).card : ℝ) / (Nat.cast (seq k) : ℝ)
    else 0
  have hy_mem : ∀ k, y k ∈ Set.univ.pi fun _ : Pattern => Set.Icc (0 : ℝ) 1 := by
    intro k t _
    by_cases ht : t ∈ F
    · simp only [y, ht, ↓reduceIte]
      have hn_pos : (0 : ℝ) < (Nat.cast (seq k) : ℝ) := by exact_mod_cast hseq_pos k
      refine ⟨by positivity, ?_⟩
      rw [div_le_one hn_pos]
      have hcap := packing_capacity_bound (wordPrefix w (seq k)) F (S k)
        (hpack_ex k).choose_spec.1 (hpack_ex k).choose_spec.2.1 (t 0)
      have hmult := multiplicity_self_pos t 0
      have h1 : ((S k).filter fun v => wordPrefix w (seq k) ∘ v = t).card ≤
          multiplicity t (t 0) * ((S k).filter fun v => wordPrefix w (seq k) ∘ v = t).card :=
        Nat.le_mul_of_pos_left _ hmult
      have h2 : multiplicity t (t 0) * ((S k).filter fun v => wordPrefix w (seq k) ∘ v = t).card ≤
          ∑ s ∈ F, multiplicity s (t 0) * ((S k).filter fun v => wordPrefix w (seq k) ∘ v = s).card :=
        Finset.single_le_sum
          (f := fun s => multiplicity s (t 0) * ((S k).filter fun v => wordPrefix w (seq k) ∘ v = s).card)
          (fun _ _ => Nat.zero_le _) ht
      have hle : ∀ (m : ℕ) (P : Fin m → Prop) [DecidablePred P],
          (Finset.univ.filter P).card ≤ m := fun m P _ =>
        (Finset.card_filter_le _ _).trans_eq (by simp)
      have h3 := hle (seq k) (fun i => wordPrefix w (seq k) i = t 0)
      exact_mod_cast le_trans (le_trans h1 h2) (le_trans hcap (by convert h3))
    · simp [y, ht]
  have hcomp : IsCompact (Set.univ.pi fun _ : Pattern => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨y₀, _, φ, hφ_mono, hφ_lim⟩ := hcomp.tendsto_subseq hy_mem
  have hy₀_feas : feasible F p y₀ := by
    refine ⟨fun t ht => ?_, fun a => ?_⟩
    · have hlim_t := (tendsto_pi_nhds.mp hφ_lim) t
      exact ge_of_tendsto' hlim_t fun k => by
        dsimp only [Function.comp_apply, y]
        simp only [ht, ↓reduceIte]
        positivity
    · have hlim_lhs : Tendsto (fun k => ∑ t ∈ F, (multiplicity t a : ℝ) * y (φ k) t) atTop
          (𝓝 (∑ t ∈ F, (multiplicity t a : ℝ) * y₀ t)) :=
        tendsto_finsetSum F fun t _ => ((tendsto_pi_nhds.mp hφ_lim) t).const_mul _
      have hlim_rhs : Tendsto (fun k => letterFreq w (seq (φ k)) a) atTop (𝓝 (p a)) :=
        (hfreq a).comp (hseq_strict.comp hφ_mono).tendsto_atTop
      refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall fun k => ?_)
      have hn_pos : (0 : ℝ) < (Nat.cast (seq (φ k)) : ℝ) := by exact_mod_cast hseq_pos (φ k)
      have hcap := packing_capacity_bound (wordPrefix w (seq (φ k))) F (S (φ k))
        (hpack_ex (φ k)).choose_spec.1 (hpack_ex (φ k)).choose_spec.2.1 a
      have hcapR := (Nat.cast_le (α := ℝ)).mpr hcap
      push_cast at hcapR
      have hlhs : ∑ t ∈ F, (multiplicity t a : ℝ) * y (φ k) t =
          (∑ t ∈ F, (multiplicity t a : ℝ) *
            (((S (φ k)).filter fun v => wordPrefix w (seq (φ k)) ∘ v = t).card : ℝ)) /
            (Nat.cast (seq (φ k)) : ℝ) := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro t ht
        simp only [y, ht, ↓reduceIte]
        ring
      dsimp only
      rw [hlhs, letterFreq]
      exact div_le_div_of_nonneg_right (by convert hcapR <;> rfl) (le_of_lt hn_pos)
  have hsum_y : ∀ k, ∑ t ∈ F, y k t = (packing (wordPrefix w (seq k)) F : ℝ) / (Nat.cast (seq k) : ℝ) := by
    intro k
    rw [← (hpack_ex k).choose_spec.2.2]
    have hmaps : ∀ v ∈ S k, wordPrefix w (seq k) ∘ v ∈ F := fun v hv => by
      have hv' := (hpack_ex k).choose_spec.1 hv
      simp only [occurs, Finset.mem_filter, Finset.mem_univ, true_and] at hv'
      exact hv'.2
    have hcard : (S k).card = ∑ t ∈ F, ((S k).filter fun v => wordPrefix w (seq k) ∘ v = t).card := by
      have h := Finset.sum_fiberwise_of_maps_to (s := S k) (t := F)
        (g := fun v => wordPrefix w (seq k) ∘ v) hmaps (fun _ => (1 : ℕ))
      simpa using h.symm
    rw [hcard, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t ht
    simp [y, ht, div_eq_mul_inv]
  have hlim_sum : Tendsto (fun k => ∑ t ∈ F, y (φ k) t) atTop (𝓝 (∑ t ∈ F, y₀ t)) :=
    tendsto_finsetSum F fun t _ => (tendsto_pi_nhds.mp hφ_lim) t
  have hge : R + ε ≤ ∑ t ∈ F, y₀ t := by
    refine ge_of_tendsto' hlim_sum fun k => ?_
    rw [hsum_y (φ k)]
    exact le_of_lt (hseq_gt (φ k))
  have hle : ∑ t ∈ F, y₀ t ≤ R := hR.2 ⟨y₀, hy₀_feas, rfl⟩
  linarith

private lemma countUpTo_eq_range_card (w : ℕ → Letter) (a : Letter) (n : ℕ) :
    countUpTo w a n = ((Finset.range n).filter fun k => w k = a).card := by
  induction n with
  | zero => simp [countUpTo]
  | succ n ih =>
    rw [countUpTo, ih, Finset.range_add_one, Finset.filter_insert]
    split_ifs with hw
    · rw [Finset.card_insert_of_notMem (by simp)]
    · simp

private lemma block_count_eq_sub (w : ℕ → Letter) (a : Letter) {n l r : ℕ}
    (hlr : l ≤ r) (hrn : r ≤ n) :
    (Finset.univ.filter fun i : Fin n => l ≤ i.val ∧ i.val < r ∧ w i.val = a).card +
      countUpTo w a l = countUpTo w a r := by
  rw [countUpTo_eq_range_card, countUpTo_eq_range_card]
  have hbij : (Finset.univ.filter fun i : Fin n => l ≤ i.val ∧ i.val < r ∧ w i.val = a).card =
      ((Finset.Ico l r).filter fun k => w k = a).card := by
    refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hi ⊢
      exact ⟨⟨hi.1, hi.2.1⟩, hi.2.2⟩
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ico] at hk
      refine ⟨⟨k, lt_of_lt_of_le hk.1.2 hrn⟩, ?_, rfl⟩
      simp [hk.1.1, hk.1.2, hk.2]
  rw [hbij, ← Finset.card_union_of_disjoint]
  · congr 1
    ext k
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
    constructor
    · rintro (⟨⟨_, hk2⟩, hw⟩ | ⟨hk1, hw⟩)
      · exact ⟨hk2, hw⟩
      · exact ⟨lt_of_lt_of_le hk1 hlr, hw⟩
    · rintro ⟨hk, hw⟩
      by_cases hkl : k < l
      · exact Or.inr ⟨hkl, hw⟩
      · exact Or.inl ⟨⟨not_lt.mp hkl, hk⟩, hw⟩
  · rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hk1 hk2
    omega

private lemma tendsto_cut_div (k M : ℕ) (hM : 0 < M) :
    Tendsto (fun n : ℕ => ((k * n / M : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 ((k : ℝ) / (M : ℝ))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε + 1)
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hdiv_le : ((k * n / M : ℕ) : ℝ) ≤ (k : ℝ) * (n : ℝ) / (M : ℝ) := by
    rw [le_div_iff₀ hM_pos]
    exact_mod_cast Nat.div_mul_le_self (k * n) M
  have hdiv_gt : (k : ℝ) * (n : ℝ) / (M : ℝ) - 1 < ((k * n / M : ℕ) : ℝ) := by
    have hlt : k * n < (k * n / M + 1) * M := by
      have := Nat.lt_div_mul_add hM (a := k * n)
      linarith
    have hltR : (k : ℝ) * (n : ℝ) < (((k * n / M : ℕ) : ℝ) + 1) * (M : ℝ) := by
      exact_mod_cast hlt
    have := (div_lt_iff₀ hM_pos).mpr hltR
    linarith
  have hdiff_le : (k : ℝ) / (M : ℝ) - ((k * n / M : ℕ) : ℝ) / (n : ℝ) ≤ 1 / (n : ℝ) := by
    have h1 : (k : ℝ) / (M : ℝ) - ((k * n / M : ℕ) : ℝ) / (n : ℝ) =
        ((k : ℝ) * (n : ℝ) / (M : ℝ) - ((k * n / M : ℕ) : ℝ)) / (n : ℝ) := by
      field_simp [ne_of_gt hn_pos, ne_of_gt hM_pos]
    rw [h1]
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hn_pos)
  have hdiff_nn : 0 ≤ (k : ℝ) / (M : ℝ) - ((k * n / M : ℕ) : ℝ) / (n : ℝ) := by
    have h1 : (k : ℝ) / (M : ℝ) - ((k * n / M : ℕ) : ℝ) / (n : ℝ) =
        ((k : ℝ) * (n : ℝ) / (M : ℝ) - ((k * n / M : ℕ) : ℝ)) / (n : ℝ) := by
      field_simp [ne_of_gt hn_pos, ne_of_gt hM_pos]
    rw [h1]
    exact div_nonneg (by linarith) (le_of_lt hn_pos)
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hdiff_nn]
  have h1 : 1 / (n : ℝ) < ε := by
    rw [div_lt_iff₀ hn_pos]
    have hlt : 1 / ε < (n : ℝ) := lt_of_lt_of_le (by linarith : 1 / ε < (N : ℝ)) (by exact_mod_cast hnN)
    have := (div_lt_iff₀ hε).mp hlt
    linarith
  linarith

private lemma tendsto_countUpTo_cut_div {w : ℕ → Letter} {p : Letter → ℝ} (hfreq : Freq w p)
    (a : Letter) (k M : ℕ) (hM : 0 < M) :
    Tendsto (fun n : ℕ => (countUpTo w a (k * n / M) : ℝ) / (n : ℝ)) atTop
      (𝓝 (p a * ((k : ℝ) / (M : ℝ)))) := by
  by_cases hk : k = 0
  · subst hk
    simp [countUpTo]
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
    have hcut_inf : Tendsto (fun n : ℕ => k * n / M) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨b * M, fun n hn => ?_⟩
      have h1 : b * M ≤ k * n := by
        calc b * M ≤ 1 * n := by linarith
          _ ≤ k * n := Nat.mul_le_mul_right n hk_pos
      exact (Nat.le_div_iff_mul_le hM).mpr h1
    have hf : Tendsto (fun m : ℕ => (countUpTo w a m : ℝ) / (m : ℝ)) atTop (𝓝 (p a)) := by
      refine (hfreq a).congr fun m => ?_
      rw [letterFreq_eq_occ1, countUpTo_eq_card]
    have hprod := (hf.comp hcut_inf).mul (tendsto_cut_div k M hM)
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop M] with n hn
    have hcut_pos : 0 < k * n / M := by
      apply Nat.div_pos
      · calc M = 1 * M := (one_mul M).symm
          _ ≤ k * n := Nat.mul_le_mul hk_pos hn
      · exact hM
    have hne : ((k * n / M : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [Function.comp_apply]
    field_simp [hne]

private lemma tendsto_block_count_div {w : ℕ → Letter} {p : Letter → ℝ} (hfreq : Freq w p)
    (M : ℕ) (hM : 0 < M) (s : Fin M) (a : Letter) :
    Tendsto (fun n : ℕ =>
      ((Finset.univ.filter fun i : Fin n =>
          s.val * n / M ≤ i.val ∧ i.val < (s.val + 1) * n / M ∧ w i.val = a).card : ℝ) / (n : ℝ))
      atTop (𝓝 (p a / (M : ℝ))) := by
  have h1 := tendsto_countUpTo_cut_div hfreq a (s.val + 1) M hM
  have h2 := tendsto_countUpTo_cut_div hfreq a s.val M hM
  have hsub := h1.sub h2
  have hlim : p a * (((s.val + 1 : ℕ) : ℝ) / (M : ℝ)) - p a * ((s.val : ℝ) / (M : ℝ)) =
      p a / (M : ℝ) := by
    push_cast
    ring
  rw [hlim] at hsub
  refine hsub.congr fun n => ?_
  have hlr : s.val * n / M ≤ (s.val + 1) * n / M :=
    Nat.div_le_div_right (Nat.mul_le_mul_right n (Nat.le_succ _))
  have hrn : (s.val + 1) * n / M ≤ n := by
    rw [Nat.div_le_iff_le_mul_add_pred hM]
    have hsle : s.val + 1 ≤ M := s.isLt
    have hmul : (s.val + 1) * n ≤ M * n := Nat.mul_le_mul_right n hsle
    have hcomm : M * n = n * M := Nat.mul_comm M n
    omega
  have heq := block_count_eq_sub w a hlr hrn
  have heqR : ((Finset.univ.filter fun i : Fin n =>
      s.val * n / M ≤ i.val ∧ i.val < (s.val + 1) * n / M ∧ w i.val = a).card : ℝ) =
      (countUpTo w a ((s.val + 1) * n / M) : ℝ) - (countUpTo w a (s.val * n / M) : ℝ) := by
    have : ((Finset.univ.filter fun i : Fin n =>
        s.val * n / M ≤ i.val ∧ i.val < (s.val + 1) * n / M ∧ w i.val = a).card : ℝ) +
        (countUpTo w a (s.val * n / M) : ℝ) = (countUpTo w a ((s.val + 1) * n / M) : ℝ) := by
      exact_mod_cast heq
    linarith
  rw [heqR, sub_div]

private lemma packing_lower_bound_of_blocks (w : ℕ → Letter) (F : Finset Pattern)
    (n M : ℕ) (hM : 3 ≤ M) (q : Pattern → ℕ)
    (hcap : ∀ (s : Fin M) (a : Letter),
      ∑ t ∈ F, multiplicity t a * q t ≤
        (Finset.univ.filter fun i : Fin n =>
          s.val * n / M ≤ i.val ∧ i.val < (s.val + 1) * n / M ∧ w i.val = a).card) :
    (M - 2) * (∑ t ∈ F, q t) ≤ packing (wordPrefix w n) F := by
  let BlockPos (s : Fin M) (a : Letter) : Type :=
    { i : Fin n // s.val * n / M ≤ i.val ∧ i.val < (s.val + 1) * n / M ∧ w i.val = a }
  let Slot (s : Fin M) (a : Letter) : Type :=
    { u : Fin (M - 2) × (Σ t : F, Fin (q t.1)) × Fin 3 //
      u.1.val + u.2.2.val = s.val ∧ u.2.1.1.1 u.2.2 = a }
  have hslot_le : ∀ (s : Fin M) (a : Letter),
      Fintype.card (Slot s a) ≤ Fintype.card (BlockPos s a) := by
    intro s a
    let Target (a : Letter) : Type := Σ t : F, { j : Fin 3 // t.1 j = a } × Fin (q t.1)
    let toTgt : Slot s a → Target a := fun u => ⟨u.1.2.1.1, ⟨u.1.2.2, u.2.2⟩, u.1.2.1.2⟩
    have htoTgt_inj : Function.Injective toTgt := by
      intro u₁ u₂ h
      rcases u₁ with ⟨⟨r₁, ⟨t₁, m₁⟩, j₁⟩, hs₁, ha₁⟩
      rcases u₂ with ⟨⟨r₂, ⟨t₂, m₂⟩, j₂⟩, hs₂, ha₂⟩
      have ht : t₁ = t₂ := by
        simpa [toTgt] using congrArg Sigma.fst h
      subst ht
      have hpair := eq_of_heq (Sigma.mk.inj_iff.mp h).2
      have hj : j₁ = j₂ := congrArg Subtype.val (congrArg Prod.fst hpair)
      have hm : m₁ = m₂ := congrArg Prod.snd hpair
      subst hj; subst hm
      dsimp only at hs₁ hs₂
      have hr : r₁ = r₂ := Fin.ext (by omega)
      subst hr
      rfl
    have h1 : Fintype.card (Slot s a) ≤ Fintype.card (Target a) :=
      Fintype.card_le_of_injective toTgt htoTgt_inj
    have h2 : Fintype.card (Target a) = ∑ t ∈ F, multiplicity t a * q t := by
      simp only [Target, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
      rw [Finset.sum_coe_sort F (fun t => Fintype.card { j : Fin 3 // t j = a } * q t)]
      apply Finset.sum_congr rfl
      intro t _
      congr 1
      unfold multiplicity
      rw [Fintype.card_subtype]
    have h3 : Fintype.card (BlockPos s a) =
        (Finset.univ.filter fun i : Fin n =>
          s.val * n / M ≤ i.val ∧ i.val < (s.val + 1) * n / M ∧ w i.val = a).card := by
      rw [Fintype.card_subtype]
    have hca := hcap s a
    omega
  have hemb_ex : ∀ (s : Fin M) (a : Letter), Nonempty (Slot s a ↪ BlockPos s a) :=
    fun s a => Function.Embedding.nonempty_of_card_le (hslot_le s a)
  let φ : (s : Fin M) → (a : Letter) → (Slot s a ↪ BlockPos s a) :=
    fun s a => (hemb_ex s a).some
  let TriIdx : Type := Fin (M - 2) × (Σ t : F, Fin (q t.1))
  let mkTriple : TriIdx → Triple n := fun τ j =>
    let s : Fin M := ⟨τ.1.val + j.val, by omega⟩
    let a : Letter := τ.2.1.1 j
    (φ s a ⟨(τ.1, τ.2, j), rfl, rfl⟩).1
  have hmk_disj : ∀ (τ₁ τ₂ : TriIdx) (j₁ j₂ : Fin 3),
      mkTriple τ₁ j₁ = mkTriple τ₂ j₂ → τ₁ = τ₂ ∧ j₁ = j₂ := by
    intro τ₁ τ₂ j₁ j₂ heq
    let s₁ : Fin M := ⟨τ₁.1.val + j₁.val, by omega⟩
    let s₂ : Fin M := ⟨τ₂.1.val + j₂.val, by omega⟩
    have hp₁ := (φ s₁ (τ₁.2.1.1 j₁) ⟨(τ₁.1, τ₁.2, j₁), rfl, rfl⟩).2
    have hp₂ := (φ s₂ (τ₂.2.1.1 j₂) ⟨(τ₂.1, τ₂.2, j₂), rfl, rfl⟩).2
    have hs_eq : s₁ = s₂ := by
      apply Fin.ext
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmid : (s₁.val + 1) * n / M ≤ s₂.val * n / M :=
          Nat.div_le_div_right (Nat.mul_le_mul_right n hlt)
        have hval : (mkTriple τ₁ j₁).val = (mkTriple τ₂ j₂).val := congrArg Fin.val heq
        have hlt1 : (mkTriple τ₁ j₁).val < (s₁.val + 1) * n / M := hp₁.2.1
        have hge2 : s₂.val * n / M ≤ (mkTriple τ₂ j₂).val := hp₂.1
        omega
      · have hmid : (s₂.val + 1) * n / M ≤ s₁.val * n / M :=
          Nat.div_le_div_right (Nat.mul_le_mul_right n hgt)
        have hval : (mkTriple τ₁ j₁).val = (mkTriple τ₂ j₂).val := congrArg Fin.val heq
        have hlt2 : (mkTriple τ₂ j₂).val < (s₂.val + 1) * n / M := hp₂.2.1
        have hge1 : s₁.val * n / M ≤ (mkTriple τ₁ j₁).val := hp₁.1
        omega
    have ha_eq : τ₁.2.1.1 j₁ = τ₂.2.1.1 j₂ := by
      have hw1 : w (mkTriple τ₁ j₁).val = τ₁.2.1.1 j₁ := hp₁.2.2
      have hw2 : w (mkTriple τ₂ j₂).val = τ₂.2.1.1 j₂ := hp₂.2.2
      rw [← hw1, ← hw2, heq]
    have hval : (τ₁.1, τ₁.2, j₁) = (τ₂.1, τ₂.2, j₂) := by
      have hgen : ∀ (s₁' s₂' : Fin M) (a₁' a₂' : Letter)
          (x₁ : Slot s₁' a₁') (x₂ : Slot s₂' a₂'),
          s₁' = s₂' → a₁' = a₂' → (φ s₁' a₁' x₁).1 = (φ s₂' a₂' x₂).1 → x₁.1 = x₂.1 := by
        rintro s₁' _ a₁' _ x₁ x₂ rfl rfl hφ
        exact congrArg Subtype.val ((φ s₁' a₁').injective (Subtype.ext hφ))
      exact hgen s₁ s₂ (τ₁.2.1.1 j₁) (τ₂.2.1.1 j₂)
        ⟨(τ₁.1, τ₁.2, j₁), rfl, rfl⟩ ⟨(τ₂.1, τ₂.2, j₂), rfl, rfl⟩ hs_eq ha_eq heq
    have hr : τ₁.1 = τ₂.1 := congrArg (fun p => p.1) hval
    have h2 : τ₁.2 = τ₂.2 := congrArg (fun p => p.2.1) hval
    have hj : j₁ = j₂ := congrArg (fun p => p.2.2) hval
    exact ⟨Prod.ext hr h2, hj⟩
  have hmk_inj : Function.Injective mkTriple := fun τ₁ τ₂ h =>
    (hmk_disj τ₁ τ₂ 0 0 (congrFun h 0)).1
  let S : Finset (Triple n) := Finset.univ.image mkTriple
  have hS_sub : S ⊆ occurs (wordPrefix w n) F := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨τ, _, rfl⟩
    simp only [occurs, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · intro j₁ j₂ hj
      let s₁ : Fin M := ⟨τ.1.val + j₁.val, by omega⟩
      let s₂ : Fin M := ⟨τ.1.val + j₂.val, by omega⟩
      have hp₁ := (φ s₁ (τ.2.1.1 j₁) ⟨(τ.1, τ.2, j₁), rfl, rfl⟩).2
      have hp₂ := (φ s₂ (τ.2.1.1 j₂) ⟨(τ.1, τ.2, j₂), rfl, rfl⟩).2
      have hlt : s₁.val + 1 ≤ s₂.val := by
        change τ.1.val + j₁.val + 1 ≤ τ.1.val + j₂.val
        have : j₁.val < j₂.val := hj
        omega
      have hmid : (s₁.val + 1) * n / M ≤ s₂.val * n / M :=
        Nat.div_le_div_right (Nat.mul_le_mul_right n hlt)
      change (mkTriple τ j₁).val < (mkTriple τ j₂).val
      have h1 : (mkTriple τ j₁).val < (s₁.val + 1) * n / M := hp₁.2.1
      have h2 : s₂.val * n / M ≤ (mkTriple τ j₂).val := hp₂.1
      omega
    · have hcomp : wordPrefix w n ∘ mkTriple τ = τ.2.1.1 := by
        funext j
        exact (φ ⟨τ.1.val + j.val, by omega⟩ (τ.2.1.1 j) ⟨(τ.1, τ.2, j), rfl, rfl⟩).2.2.2
      rw [hcomp]
      exact τ.2.1.2
  have hS_disj : positionDisjoint S := by
    intro u hu v hv huv i j heq
    rcases Finset.mem_image.mp hu with ⟨τ₁, _, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨τ₂, _, rfl⟩
    exact huv (congrArg mkTriple (hmk_disj τ₁ τ₂ i j heq).1)
  have hS_card : S.card = (M - 2) * (∑ t ∈ F, q t) := by
    rw [Finset.card_image_of_injective _ hmk_inj, Finset.card_univ]
    simp only [TriIdx, Fintype.card_prod, Fintype.card_fin, Fintype.card_sigma]
    rw [Finset.sum_coe_sort F q]
  rw [← hS_card]
  unfold packing
  refine Finset.le_sup (f := Finset.card) ?_
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨hS_sub, hS_disj⟩

private lemma packing_lower_bound {w : ℕ → Letter} {p : Letter → ℝ} (hfreq : Freq w p)
    (F : Finset Pattern) {R : ℝ} (hR : IsGreatest (objectives F p) R) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      R - ε ≤ (packing (wordPrefix w n) F : ℝ) / (n : ℝ) := by
  intro ε hε
  rcases hR.1 with ⟨x, hx, hR_eq⟩
  by_cases hR0 : R ≤ 0
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnn : 0 ≤ (packing (wordPrefix w n) F : ℝ) / (n : ℝ) := by positivity
    linarith
  · push Not at hR0
    -- Choose η ∈ (0, 1) and M ≥ 3 such that (1 - η) * ((M - 2) / M) * R ≥ R - ε / 2
    let η : ℝ := min (1 / 2) (ε / (4 * R))
    have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
    have hη_le_half : η ≤ 1 / 2 := min_le_left _ _
    have hη_le : η ≤ ε / (4 * R) := min_le_right _ _
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (8 * R / ε + 3)
    let M : ℕ := max M₀ 3
    have hM3 : 3 ≤ M := le_max_right _ _
    have hM_pos : 0 < M := by omega
    have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    let x' : Pattern → ℝ := fun t => (1 - η) * x t
    have hx'_nn : ∀ t ∈ F, 0 ≤ x' t := fun t ht => mul_nonneg (by linarith) (hx.1 t ht)
    -- For each (s, a), eventually the block count exceeds ∑ t ∈ F, mult t a * ⌊x' t * n / M⌋
    have hblock_ev : ∀ (s : Fin M) (a : Letter), ∀ᶠ n : ℕ in atTop,
        ∑ t ∈ F, multiplicity t a * Nat.floor (x' t * (n : ℝ) / (M : ℝ)) ≤
          (Finset.univ.filter fun i : Fin n =>
            s.val * n / M ≤ i.val ∧ i.val < (s.val + 1) * n / M ∧ w i.val = a).card := by
      intro s a
      by_cases hpa : p a = 0
      · filter_upwards with n
        have hzero : ∀ t ∈ F, multiplicity t a * Nat.floor (x' t * (n : ℝ) / (M : ℝ)) = 0 := by
          intro t ht
          by_cases hma : multiplicity t a = 0
          · simp [hma]
          · have hma_pos : (0 : ℝ) < (multiplicity t a : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hma
            have hle : (multiplicity t a : ℝ) * x t ≤ 0 := by
              have h1 := Finset.single_le_sum (f := fun u => (multiplicity u a : ℝ) * x u)
                (fun u hu => mul_nonneg (Nat.cast_nonneg _) (hx.1 u hu)) ht
              linarith [hx.2 a]
            have hxt0 : x t = 0 := by nlinarith [hx.1 t ht]
            simp [x', hxt0]
        rw [Finset.sum_eq_zero hzero]
        exact Nat.zero_le _
      · have hpa_pos : 0 < p a := lt_of_le_of_ne (freq_nonneg hfreq a) (Ne.symm hpa)
        have htend := tendsto_block_count_div hfreq M hM_pos s a
        have hgap : (1 - η) * p a / (M : ℝ) < p a / (M : ℝ) := by
          have : (1 - η) * p a < p a := by nlinarith
          exact div_lt_div_of_pos_right this hM_posR
        have hev := htend.eventually (lt_mem_nhds hgap)
        filter_upwards [hev, eventually_ge_atTop 1] with n hn_lt hn1
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        have h1 : (∑ t ∈ F, (multiplicity t a : ℝ) * (Nat.floor (x' t * (n : ℝ) / (M : ℝ)) : ℝ)) ≤
            ((1 - η) * p a / (M : ℝ)) * (n : ℝ) := by
          calc ∑ t ∈ F, (multiplicity t a : ℝ) * (Nat.floor (x' t * (n : ℝ) / (M : ℝ)) : ℝ)
              ≤ ∑ t ∈ F, (multiplicity t a : ℝ) * (x' t * (n : ℝ) / (M : ℝ)) := by
                apply Finset.sum_le_sum
                intro t ht
                apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
                exact Nat.floor_le (by positivity [hx'_nn t ht])
            _ = (1 - η) * (∑ t ∈ F, (multiplicity t a : ℝ) * x t) * ((n : ℝ) / (M : ℝ)) := by
                rw [Finset.mul_sum, Finset.sum_mul]
                apply Finset.sum_congr rfl
                intro t _
                simp only [x']
                ring
            _ ≤ (1 - η) * p a * ((n : ℝ) / (M : ℝ)) := by
                have hnn1 : 0 ≤ (1 - η) := by linarith
                have hnn2 : 0 ≤ (n : ℝ) / (M : ℝ) := by positivity
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hx.2 a) hnn1) hnn2
            _ = ((1 - η) * p a / (M : ℝ)) * (n : ℝ) := by ring
        have h2 : ((1 - η) * p a / (M : ℝ)) * (n : ℝ) <
            ((Finset.univ.filter fun i : Fin n =>
              s.val * n / M ≤ i.val ∧ i.val < (s.val + 1) * n / M ∧ w i.val = a).card : ℝ) :=
          (lt_div_iff₀ hn_pos).mp hn_lt
        exact_mod_cast le_of_lt (lt_of_le_of_lt h1 h2)
    have hall : ∀ᶠ n : ℕ in atTop, ∀ (s : Fin M) (a : Letter),
        ∑ t ∈ F, multiplicity t a * Nat.floor (x' t * (n : ℝ) / (M : ℝ)) ≤
          (Finset.univ.filter fun i : Fin n =>
            s.val * n / M ≤ i.val ∧ i.val < (s.val + 1) * n / M ∧ w i.val = a).card := by
      have h1 : ∀ s : Fin M, ∀ᶠ n : ℕ in atTop, ∀ a : Letter,
          ∑ t ∈ F, multiplicity t a * Nat.floor (x' t * (n : ℝ) / (M : ℝ)) ≤
            (Finset.univ.filter fun i : Fin n =>
              s.val * n / M ≤ i.val ∧ i.val < (s.val + 1) * n / M ∧ w i.val = a).card :=
        fun s => Filter.eventually_all.mpr fun a => hblock_ev s a
      exact Filter.eventually_all.mpr h1
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((2 * ((M : ℝ) * (F.card : ℝ) + 1)) / ε + 1)
    filter_upwards [hall, eventually_ge_atTop (max N₁ 1)] with n hcap_n hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hnN : N₁ ≤ n := le_trans (le_max_left _ _) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hpack := packing_lower_bound_of_blocks w F n M hM3
      (fun t => Nat.floor (x' t * (n : ℝ) / (M : ℝ))) hcap_n
    have hpackR : ((M - 2 : ℕ) : ℝ) * (∑ t ∈ F, (Nat.floor (x' t * (n : ℝ) / (M : ℝ)) : ℝ)) ≤
        (packing (wordPrefix w n) F : ℝ) := by
      exact_mod_cast hpack
    have hfloor_lb : ∑ t ∈ F, (x' t * (n : ℝ) / (M : ℝ) - 1) ≤
        ∑ t ∈ F, (Nat.floor (x' t * (n : ℝ) / (M : ℝ)) : ℝ) := by
      apply Finset.sum_le_sum
      intro t _
      linarith [Nat.lt_floor_add_one (x' t * (n : ℝ) / (M : ℝ))]
    have hsum_x' : ∑ t ∈ F, (x' t * (n : ℝ) / (M : ℝ) - 1) =
        (1 - η) * R * (n : ℝ) / (M : ℝ) - (F.card : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      have h1 : ∑ t ∈ F, x' t * (n : ℝ) / (M : ℝ) = (1 - η) * (∑ t ∈ F, x t) * (n : ℝ) / (M : ℝ) := by
        rw [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro t _
        simp only [x']
        ring
      rw [h1, ← hR_eq]
    have hM2_cast : ((M - 2 : ℕ) : ℝ) = (M : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    have hM2_nn : (0 : ℝ) ≤ (M : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM3
      linarith
    have hlb1 : ((M : ℝ) - 2) * ((1 - η) * R * (n : ℝ) / (M : ℝ) - (F.card : ℝ)) ≤
        (packing (wordPrefix w n) F : ℝ) := by
      rw [← hM2_cast, ← hsum_x']
      exact le_trans (mul_le_mul_of_nonneg_left hfloor_lb (by positivity)) hpackR
    have hlb2 : ((M : ℝ) - 2) / (M : ℝ) * (1 - η) * R - ((M : ℝ) * (F.card : ℝ)) / (n : ℝ) ≤
        (packing (wordPrefix w n) F : ℝ) / (n : ℝ) := by
      have hdiv := div_le_div_of_nonneg_right hlb1 (le_of_lt hn_pos)
      have hrew : ((M : ℝ) - 2) * ((1 - η) * R * (n : ℝ) / (M : ℝ) - (F.card : ℝ)) / (n : ℝ) =
          ((M : ℝ) - 2) / (M : ℝ) * (1 - η) * R - (((M : ℝ) - 2) * (F.card : ℝ)) / (n : ℝ) := by
        field_simp [ne_of_gt hn_pos, ne_of_gt hM_posR]
      rw [hrew] at hdiv
      have hF : (((M : ℝ) - 2) * (F.card : ℝ)) / (n : ℝ) ≤ ((M : ℝ) * (F.card : ℝ)) / (n : ℝ) := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hn_pos)
        nlinarith [Nat.cast_nonneg (α := ℝ) F.card]
      linarith
    -- Bound each of the three error pieces by ε / 4, ε / 4, ε / 2
    have hηR : η * R ≤ ε / 4 := by
      have := mul_le_mul_of_nonneg_right hη_le (le_of_lt hR0)
      have h4 : ε / (4 * R) * R = ε / 4 := by field_simp [ne_of_gt hR0]
      linarith
    have hMR : 2 * R / (M : ℝ) ≤ ε / 4 := by
      have hM_gt : 8 * R / ε < (M : ℝ) :=
        lt_of_lt_of_le (by linarith : 8 * R / ε < (M₀ : ℝ)) (by exact_mod_cast le_max_left M₀ 3)
      rw [div_le_iff₀ hM_posR]
      have := (div_lt_iff₀ hε).mp hM_gt
      linarith
    have hFn : ((M : ℝ) * (F.card : ℝ)) / (n : ℝ) ≤ ε / 2 := by
      have hn_gt : (2 * ((M : ℝ) * (F.card : ℝ) + 1)) / ε < (n : ℝ) :=
        lt_of_lt_of_le (by linarith : (2 * ((M : ℝ) * (F.card : ℝ) + 1)) / ε < (N₁ : ℝ))
          (by exact_mod_cast hnN)
      rw [div_le_iff₀ hn_pos]
      have := (div_lt_iff₀ hε).mp hn_gt
      linarith
    have hprod_lb : R - (2 * R / (M : ℝ)) - η * R ≤ ((M : ℝ) - 2) / (M : ℝ) * (1 - η) * R := by
      have h1 : ((M : ℝ) - 2) / (M : ℝ) * (1 - η) * R =
          R - (2 * R / (M : ℝ)) - η * R + 2 * η * R / (M : ℝ) := by
        field_simp [ne_of_gt hM_posR]
        ring
      have hpos_extra : 0 ≤ 2 * η * R / (M : ℝ) := by positivity
      linarith
    linarith

private lemma tendsto_packing_limit {w : ℕ → Letter} {p : Letter → ℝ} (hfreq : Freq w p)
    (F : Finset Pattern) :
    ∃ R, IsGreatest (objectives F p) R ∧
      Tendsto (fun n : ℕ => (packing (wordPrefix w n) F : ℝ) / (n : ℝ)) atTop (𝓝 R) := by
  obtain ⟨R, hR⟩ := exists_isGreatest_objectives hfreq F
  refine ⟨R, hR, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hup := packing_upper_bound hfreq F hR (ε / 2) (by linarith)
  have hlo := packing_lower_bound hfreq F hR (ε / 2) (by linarith)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hup.and hlo)
  refine ⟨N, fun n hn => ?_⟩
  rcases hN n hn with ⟨h1, h2⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end PackingLimit

/-! ### Parts 4 & 5: Explicit LP optima for `increasing` and `repeated` -/

section ConcreteOptima

private lemma inc_injective : Function.Injective inc := by
  intro i j h
  have h0 := congrFun h 0
  have hv : i.val = j.val := by simpa [inc] using congrArg Fin.val h0
  exact Fin.ext hv

private lemma zig_injective : Function.Injective zig := by
  intro i j h
  have h0 := congrFun h 0
  have hv : i.val = j.val := by simpa [zig] using congrArg Fin.val h0
  exact Fin.ext hv

private lemma isGreatest_increasing :
    IsGreatest (objectives increasing (fun _ => (1 : ℝ) / 5)) (1 / 5) := by
  constructor
  · let x : Pattern → ℝ := fun t => if t = inc 0 then 1 / 5 else 0
    refine ⟨x, ⟨?_, ?_⟩, ?_⟩
    · intro t _
      by_cases ht : t = inc 0 <;> simp [x, ht]
    · intro a
      rw [increasing, Finset.sum_image (fun i _ j _ h => inc_injective h), Fin.sum_univ_three]
      have h10 : inc 1 ≠ inc 0 := fun h => by have := inc_injective h; omega
      have h20 : inc 2 ≠ inc 0 := fun h => by have := inc_injective h; omega
      simp only [x, ↓reduceIte, h10, h20, mul_zero, add_zero]
      have hm : multiplicity (inc 0) a ≤ 1 := by fin_cases a <;> decide
      have hmR : (multiplicity (inc 0) a : ℝ) ≤ 1 := by exact_mod_cast hm
      nlinarith
    · rw [increasing, Finset.sum_image (fun i _ j _ h => inc_injective h), Fin.sum_univ_three]
      have h10 : inc 1 ≠ inc 0 := fun h => by have := inc_injective h; omega
      have h20 : inc 2 ≠ inc 0 := fun h => by have := inc_injective h; omega
      simp [x, h10, h20]
  · rintro r ⟨x, hx, rfl⟩
    have h2 := hx.2 2
    rw [increasing, Finset.sum_image (fun i _ j _ h => inc_injective h), Fin.sum_univ_three] at h2 ⊢
    have m0 : multiplicity (inc 0) 2 = 1 := by decide
    have m1 : multiplicity (inc 1) 2 = 1 := by decide
    have m2 : multiplicity (inc 2) 2 = 1 := by decide
    rw [m0, m1, m2] at h2
    simpa using h2

private lemma isGreatest_repeated :
    IsGreatest (objectives repeated (fun _ => (1 : ℝ) / 5)) (23 / 80) := by
  have hne01 : zig 0 ≠ zig 1 := fun h => by have := zig_injective h; omega
  have hne02 : zig 0 ≠ zig 2 := fun h => by have := zig_injective h; omega
  have hne03 : zig 0 ≠ zig 3 := fun h => by have := zig_injective h; omega
  have hne12 : zig 1 ≠ zig 2 := fun h => by have := zig_injective h; omega
  have hne13 : zig 1 ≠ zig 3 := fun h => by have := zig_injective h; omega
  have hne23 : zig 2 ≠ zig 3 := fun h => by have := zig_injective h; omega
  constructor
  · let x : Pattern → ℝ := fun t =>
      if t = zig 0 then 1 / 10
      else if t = zig 1 then 1 / 20
      else if t = zig 2 then 3 / 40
      else if t = zig 3 then 1 / 16
      else 0
    refine ⟨x, ⟨?_, ?_⟩, ?_⟩
    · intro t _
      simp only [x]
      split_ifs <;> norm_num
    · intro a
      rw [repeated, Finset.sum_image (fun i _ j _ h => zig_injective h), Fin.sum_univ_four]
      have hx0 : x (zig 0) = 1 / 10 := by simp [x]
      have hx1 : x (zig 1) = 1 / 20 := by simp [x, hne01.symm]
      have hx2 : x (zig 2) = 3 / 40 := by simp [x, hne02.symm, hne12.symm]
      have hx3 : x (zig 3) = 1 / 16 := by simp [x, hne03.symm, hne13.symm, hne23.symm]
      rw [hx0, hx1, hx2, hx3]
      fin_cases a <;> dsimp only
      · have m0 : multiplicity (zig 0) ⟨0, by decide⟩ = 2 := by decide
        have m1 : multiplicity (zig 1) ⟨0, by decide⟩ = 0 := by decide
        have m2 : multiplicity (zig 2) ⟨0, by decide⟩ = 0 := by decide
        have m3 : multiplicity (zig 3) ⟨0, by decide⟩ = 0 := by decide
        rw [m0, m1, m2, m3]; norm_num
      · have m0 : multiplicity (zig 0) ⟨1, by decide⟩ = 1 := by decide
        have m1 : multiplicity (zig 1) ⟨1, by decide⟩ = 2 := by decide
        have m2 : multiplicity (zig 2) ⟨1, by decide⟩ = 0 := by decide
        have m3 : multiplicity (zig 3) ⟨1, by decide⟩ = 0 := by decide
        rw [m0, m1, m2, m3]; norm_num
      · have m0 : multiplicity (zig 0) ⟨2, by decide⟩ = 0 := by decide
        have m1 : multiplicity (zig 1) ⟨2, by decide⟩ = 1 := by decide
        have m2 : multiplicity (zig 2) ⟨2, by decide⟩ = 2 := by decide
        have m3 : multiplicity (zig 3) ⟨2, by decide⟩ = 0 := by decide
        rw [m0, m1, m2, m3]; norm_num
      · have m0 : multiplicity (zig 0) ⟨3, by decide⟩ = 0 := by decide
        have m1 : multiplicity (zig 1) ⟨3, by decide⟩ = 0 := by decide
        have m2 : multiplicity (zig 2) ⟨3, by decide⟩ = 1 := by decide
        have m3 : multiplicity (zig 3) ⟨3, by decide⟩ = 2 := by decide
        rw [m0, m1, m2, m3]; norm_num
      · have m0 : multiplicity (zig 0) ⟨4, by decide⟩ = 0 := by decide
        have m1 : multiplicity (zig 1) ⟨4, by decide⟩ = 0 := by decide
        have m2 : multiplicity (zig 2) ⟨4, by decide⟩ = 0 := by decide
        have m3 : multiplicity (zig 3) ⟨4, by decide⟩ = 1 := by decide
        rw [m0, m1, m2, m3]; norm_num
    · rw [repeated, Finset.sum_image (fun i _ j _ h => zig_injective h), Fin.sum_univ_four]
      have hx0 : x (zig 0) = 1 / 10 := by simp [x]
      have hx1 : x (zig 1) = 1 / 20 := by simp [x, hne01.symm]
      have hx2 : x (zig 2) = 3 / 40 := by simp [x, hne02.symm, hne12.symm]
      have hx3 : x (zig 3) = 1 / 16 := by simp [x, hne03.symm, hne13.symm, hne23.symm]
      rw [hx0, hx1, hx2, hx3]
      norm_num
  · rintro r ⟨x, hx, rfl⟩
    have hc0 := hx.2 0
    have hc1 := hx.2 1
    have hc2 := hx.2 2
    have hc3 := hx.2 3
    rw [repeated, Finset.sum_image (fun i _ j _ h => zig_injective h), Fin.sum_univ_four] at hc0 hc1 hc2 hc3 ⊢
    have m00 : multiplicity (zig 0) 0 = 2 := by decide
    have m10 : multiplicity (zig 1) 0 = 0 := by decide
    have m20 : multiplicity (zig 2) 0 = 0 := by decide
    have m30 : multiplicity (zig 3) 0 = 0 := by decide
    have m01 : multiplicity (zig 0) 1 = 1 := by decide
    have m11 : multiplicity (zig 1) 1 = 2 := by decide
    have m21 : multiplicity (zig 2) 1 = 0 := by decide
    have m31 : multiplicity (zig 3) 1 = 0 := by decide
    have m02 : multiplicity (zig 0) 2 = 0 := by decide
    have m12 : multiplicity (zig 1) 2 = 1 := by decide
    have m22 : multiplicity (zig 2) 2 = 2 := by decide
    have m32 : multiplicity (zig 3) 2 = 0 := by decide
    have m03 : multiplicity (zig 0) 3 = 0 := by decide
    have m13 : multiplicity (zig 1) 3 = 0 := by decide
    have m23 : multiplicity (zig 2) 3 = 1 := by decide
    have m33 : multiplicity (zig 3) 3 = 2 := by decide
    rw [m00, m10, m20, m30] at hc0
    rw [m01, m11, m21, m31] at hc1
    rw [m02, m12, m22, m32] at hc2
    rw [m03, m13, m23, m33] at hc3
    norm_num at hc0 hc1 hc2 hc3
    linarith

end ConcreteOptima

private lemma main_proof : type_of% @OMA.S_mo_87386.main :=
  ⟨overlapCount_eq_card_occurs,
   best_eq_packing,
   fun _ _ F hfreq => ⟨tendsto_overlapCount hfreq F, tendsto_packing_limit hfreq F⟩,
   isGreatest_increasing,
   isGreatest_repeated⟩

end OMA.S_mo_87386.Proof

theorem OMA.solution : type_of% @OMA.S_mo_87386.main :=
  OMA.S_mo_87386.Proof.main_proof
