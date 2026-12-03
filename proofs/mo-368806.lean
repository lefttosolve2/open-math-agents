import OMAStatements.S_mo_368806
import Mathlib

open OMA.S_mo_368806
open scoped Classical

private lemma wordProb_append {Σ : Type} (D : Σ → ℝ) (u v : List Σ) :
    wordProb D (u ++ v) = wordProb D u * wordProb D v := by
  simp [wordProb, List.map_append, List.prod_append]

private lemma wordProb_ofFn {Σ : Type} (D : Σ → ℝ) {n : ℕ} (w : Fin n → Σ) :
    wordProb D (List.ofFn w) = ∏ i : Fin n, D (w i) := by
  unfold wordProb
  rw [List.map_ofFn]
  exact List.prod_ofFn

private lemma sum_prod_eq_one {Σ : Type} [Fintype Σ] (D : Σ → ℝ) (hsum : ∑ a, D a = 1) (n : ℕ) :
    ∑ w : Fin n → Σ, ∏ i : Fin n, D (w i) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin n) (a : Σ) => D a)]
  simp [hsum]

private lemma isSubstring_mono_append {Σ : Type} {s u v : List Σ} (h : IsSubstring s u) :
    IsSubstring s (u ++ v) := by
  rcases h with ⟨p, q, rfl⟩
  exact ⟨p, q ++ v, by simp [List.append_assoc]⟩

private lemma isSubstring_take_mono {Σ : Type} {s t : List Σ} {a b : ℕ} (hab : a ≤ b)
    (h : IsSubstring s (t.take a)) : IsSubstring s (t.take b) := by
  have hsplit : t.take b = t.take a ++ (t.take b).drop a := by
    have : (t.take b).take a = t.take a := by
      rw [List.take_take, Nat.min_eq_left hab]
    rw [← this, List.take_append_drop]
  rw [hsplit]
  exact isSubstring_mono_append h

private lemma isSubstring_len_le {Σ : Type} {s t : List Σ} (h : IsSubstring s t) :
    s.length ≤ t.length := by
  rcases h with ⟨p, q, rfl⟩
  simp; omega

private def FirstOcc {Σ : Type} (s t : List Σ) : Prop :=
  IsSubstring s t ∧ ∀ m < t.length, ¬ IsSubstring s (t.take m)

private lemma firstOcc_iff_take_pred {Σ : Type} {s t : List Σ} (ht : 0 < t.length) :
    FirstOcc s t ↔ IsSubstring s t ∧ ¬ IsSubstring s (t.take (t.length - 1)) := by
  constructor
  · rintro ⟨hsub, hmin⟩
    exact ⟨hsub, hmin (t.length - 1) (by omega)⟩
  · rintro ⟨hsub, hnot⟩
    refine ⟨hsub, fun m hm htake => hnot (isSubstring_take_mono (by omega) htake)⟩

private lemma firstOcc_ends_with {Σ : Type} {s t : List Σ} (h : FirstOcc s t) :
    ∃ p : List Σ, t = p ++ s := by
  rcases h with ⟨⟨p, q, hEq⟩, hmin⟩
  cases q with
  | nil => exact ⟨p, by simpa using hEq⟩
  | cons a q' =>
    exfalso
    have hlt : (p ++ s).length < t.length := by
      rw [hEq]; simp
    have htake : t.take (p ++ s).length = p ++ s := by
      rw [hEq, List.append_assoc, List.take_left]
    apply hmin (p ++ s).length hlt
    rw [htake]
    exact ⟨p, [], by simp⟩

private lemma firstOcc_drop_eq_self {Σ : Type} {s t : List Σ} (h : FirstOcc s t) :
    t.drop (t.length - s.length) = s := by
  rcases firstOcc_ends_with h with ⟨p, rfl⟩
  have hlen : (p ++ s).length - s.length = p.length := by simp
  rw [hlen, List.drop_left]

private lemma list_ofFn_snoc {Σ : Type} {n : ℕ} (u : Fin n → Σ) (a : Σ) :
    List.ofFn (Fin.snoc u a) = List.ofFn u ++ [a] := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.length_ofFn] at hi1
    simp only [List.getElem_ofFn]
    by_cases h : i < n
    · rw [List.getElem_append_left (by simp [h]), List.getElem_ofFn]
      have : (⟨i, hi1⟩ : Fin (n + 1)) = Fin.castSucc ⟨i, h⟩ := rfl
      rw [this, Fin.snoc_castSucc]
    · have hi : i = n := by omega
      subst hi
      rw [List.getElem_append_right (by simp)]
      have : (⟨n, hi1⟩ : Fin (n + 1)) = Fin.last n := rfl
      rw [this, Fin.snoc_last]
      simp

private noncomputable def firstOccProb {Σ : Type} [Fintype Σ] (D : Σ → ℝ) (s : List Σ) (m : ℕ) : ℝ :=
  ∑ w : Fin m → Σ, if FirstOcc s (List.ofFn w) then ∏ i : Fin m, D (w i) else 0

private lemma substringProb_succ_sub {Σ : Type} [Fintype Σ] (D : Σ → ℝ)
    (hsum : ∑ a, D a = 1) (s : List Σ) (m : ℕ) :
    substringProb D s (m + 1) - substringProb D s m = firstOccProb D s (m + 1) := by
  let e : (Fin m → Σ) × Σ ≃ (Fin (m + 1) → Σ) :=
    { toFun := fun p => Fin.snoc p.1 p.2
      invFun := fun w => (Fin.init w, w (Fin.last m))
      left_inv := fun ⟨u, a⟩ => by ext i; · simp; · simp
      right_inv := fun w => Fin.snoc_init_self w }
  have hsub_succ : substringProb D s (m + 1) =
      ∑ u : Fin m → Σ, ∑ a : Σ,
        if IsSubstring s (List.ofFn u ++ [a]) then (∏ i : Fin m, D (u i)) * D a else 0 := by
    unfold substringProb
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a _ => ?_
    dsimp only [e]
    rw [list_ofFn_snoc, Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have hsub_m : substringProb D s m =
      ∑ u : Fin m → Σ, ∑ a : Σ,
        if IsSubstring s (List.ofFn u) then (∏ i : Fin m, D (u i)) * D a else 0 := by
    unfold substringProb
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : IsSubstring s (List.ofFn u)
    · simp only [hu, ↓reduceIte, ← Finset.mul_sum, hsum, mul_one]
    · simp [hu]
  have hfirst : firstOccProb D s (m + 1) =
      ∑ u : Fin m → Σ, ∑ a : Σ,
        if IsSubstring s (List.ofFn u ++ [a]) ∧ ¬ IsSubstring s (List.ofFn u)
        then (∏ i : Fin m, D (u i)) * D a else 0 := by
    unfold firstOccProb
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a _ => ?_
    dsimp only [e]
    rw [list_ofFn_snoc, Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have htake : (List.ofFn u ++ [a]).take ((List.ofFn u ++ [a]).length - 1) = List.ofFn u := by
      simp
    have hiff : FirstOcc s (List.ofFn u ++ [a]) ↔
        IsSubstring s (List.ofFn u ++ [a]) ∧ ¬ IsSubstring s (List.ofFn u) := by
      rw [firstOcc_iff_take_pred (by simp), htake]
    simp only [hiff]
  rw [hsub_succ, hsub_m, hfirst, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hu : IsSubstring s (List.ofFn u)
  · have hua : IsSubstring s (List.ofFn u ++ [a]) := isSubstring_mono_append hu
    simp [hu, hua]
  · by_cases hua : IsSubstring s (List.ofFn u ++ [a]) <;> simp [hu, hua]

private lemma list_ofFn_eq_append {Σ : Type} {n k : ℕ} (w : Fin (n + k) → Σ) :
    List.ofFn w =
      List.ofFn (fun i : Fin n => w ⟨i.1, by omega⟩) ++
      List.ofFn (fun j : Fin k => w ⟨n + j.1, by omega⟩) := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.length_ofFn] at hi1
    simp only [List.getElem_ofFn]
    by_cases h : i < n
    · rw [List.getElem_append_left (by simp [h]), List.getElem_ofFn]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
      congr 1; ext; dsimp; simp; omega

private lemma list_ofFn_take_eq {Σ : Type} {n k : ℕ} (w : Fin (n + k) → Σ) :
    (List.ofFn w).take n = List.ofFn (fun i : Fin n => w ⟨i.1, by omega⟩) := by
  rw [list_ofFn_eq_append w]
  have hlen : (List.ofFn (fun i : Fin n => w ⟨i.1, by omega⟩)).length = n := by simp
  conv_lhs => rw [← hlen]
  exact List.take_left

private lemma ofFn_append_take_list {Σ : Type} {n r : ℕ} (u : Fin n → Σ) (s : List Σ)
    (hr : r ≤ s.length) :
    ∃ v : Fin (n + r) → Σ, List.ofFn v = List.ofFn u ++ s.take r := by
  refine ⟨fun i => if h : i.1 < n then u ⟨i.1, h⟩ else s[i.1 - n]'(by omega), ?_⟩
  apply List.ext_getElem
  · simp [Nat.min_eq_left hr]
  · intro i hi1 hi2
    simp only [List.length_ofFn] at hi1
    simp only [List.getElem_ofFn]
    split_ifs with h
    · rw [List.getElem_append_left (by simp [h]), List.getElem_ofFn]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_take]
      simp

theorem OMA.solution : type_of% @OMA.S_mo_368806.main := by
  intro Σ _ _ D s _ hsum hslen
  constructor
  · intro n hn
    unfold substringProb
    apply Finset.sum_eq_zero
    intro w _
    have hnot : ¬ IsSubstring s (List.ofFn w) := fun h => by
      have := isSubstring_len_le h
      simp at this
      omega
    simp [hnot]
  · intro n
    have h1sub : 1 - substringProb D s n =
        ∑ u : Fin n → Σ, if ¬ IsSubstring s (List.ofFn u) then ∏ i : Fin n, D (u i) else 0 := by
      have htot := sum_prod_eq_one D hsum n
      unfold substringProb
      rw [← htot, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : IsSubstring s (List.ofFn u) <;> simp [hu]
    rw [h1sub, Finset.sum_mul]
    have hrhs : ∑ r ∈ Finset.Icc 1 s.length,
          (if s.drop (s.length - r) = s.take r then
            (substringProb D s (n + r) - substringProb D s (n + r - 1)) * wordProb D (s.drop r)
          else 0) =
        ∑ r ∈ Finset.Icc 1 s.length,
          ∑ v : Fin (n + r) → Σ,
            if s.drop (s.length - r) = s.take r ∧ FirstOcc s (List.ofFn v) then
              (∏ i : Fin (n + r), D (v i)) * wordProb D (s.drop r)
            else 0 := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hsub_eq : substringProb D s (n + r) - substringProb D s (n + r - 1) =
          firstOccProb D s (n + r) := by
        have hnr : n + r = (n + r - 1) + 1 := by omega
        conv_lhs => rw [hnr]
        conv_rhs => rw [hnr]
        exact substringProb_succ_sub D hsum s (n + r - 1)
      rw [hsub_eq]
      unfold firstOccProb
      by_cases hov : s.drop (s.length - r) = s.take r
      · simp only [hov, true_and, ↓reduceIte, Finset.sum_mul]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hv : FirstOcc s (List.ofFn v) <;> simp [hv]
      · simp [hov]
    rw [hrhs]
    let S_left : Finset (Fin n → Σ) :=
      Finset.univ.filter (fun u : Fin n → Σ => ¬ IsSubstring s (List.ofFn u))
    have hL : (∑ u : Fin n → Σ,
        (if ¬ IsSubstring s (List.ofFn u) then ∏ i : Fin n, D (u i) else 0) * wordProb D s) =
        ∑ u ∈ S_left, wordProb D (List.ofFn u ++ s) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hnot : ¬ IsSubstring s (List.ofFn u) := (Finset.mem_filter.mp hu).2
      simp only [hnot, ↓reduceIte, wordProb_append, wordProb_ofFn]
    rw [hL]
    let S_right : Finset (Σ r : Finset.Icc 1 s.length, (Fin (n + r.1) → Σ)) :=
      Finset.univ.filter (fun p =>
        s.drop (s.length - p.1.1) = s.take p.1.1 ∧ FirstOcc s (List.ofFn p.2))
    have hR : (∑ r ∈ Finset.Icc 1 s.length,
        ∑ v : Fin (n + r) → Σ,
          if s.drop (s.length - r) = s.take r ∧ FirstOcc s (List.ofFn v) then
            (∏ i : Fin (n + r), D (v i)) * wordProb D (s.drop r)
          else 0) =
        ∑ p ∈ S_right, wordProb D (List.ofFn p.2 ++ s.drop p.1.1) := by
      rw [← Finset.sum_coe_sort (Finset.Icc 1 s.length), ← Fintype.sum_sigma]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : s.drop (s.length - p.1.1) = s.take p.1.1 ∧ FirstOcc s (List.ofFn p.2)
      · simp only [hp, ↓reduceIte, wordProb_append, wordProb_ofFn]
      · simp [hp]
    rw [hR]
    symm
    refine Finset.sum_bij
      (fun p _ => (fun i : Fin n => p.2 ⟨i.1, by have := (Finset.mem_Icc.mp p.1.2).1; omega⟩))
      ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨_, _, hfo⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hr1 : 1 ≤ p.1.1 := (Finset.mem_Icc.mp p.1.2).1
      rw [← list_ofFn_take_eq p.2]
      exact hfo.2 n (by simp; omega)
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_filter.mp hp₁ with ⟨_, hov₁, hfo₁⟩
      rcases Finset.mem_filter.mp hp₂ with ⟨_, hov₂, hfo₂⟩
      have hlen1 : (List.ofFn p₁.2).length = n + p₁.1.1 := List.length_ofFn
      have hlen2 : (List.ofFn p₂.2).length = n + p₂.1.1 := List.length_ofFn
      have hv1 : List.ofFn p₁.2 =
          List.ofFn (fun i : Fin n => p₁.2 ⟨i.1, by have := (Finset.mem_Icc.mp p₁.1.2).1; omega⟩) ++
            s.take p₁.1.1 := by
        have hdrop := firstOcc_drop_eq_self hfo₁
        have hr1 : p₁.1.1 ≤ s.length := (Finset.mem_Icc.mp p₁.1.2).2
        have htail : (List.ofFn p₁.2).drop n = s.take p₁.1.1 := by
          rw [← hov₁, ← hdrop, List.drop_drop]
          congr 1; rw [hlen1]; omega
        rw [← list_ofFn_take_eq p₁.2, ← htail, List.take_append_drop]
      have hv2 : List.ofFn p₂.2 =
          List.ofFn (fun i : Fin n => p₂.2 ⟨i.1, by have := (Finset.mem_Icc.mp p₂.1.2).1; omega⟩) ++
            s.take p₂.1.1 := by
        have hdrop := firstOcc_drop_eq_self hfo₂
        have hr2 : p₂.1.1 ≤ s.length := (Finset.mem_Icc.mp p₂.1.2).2
        have htail : (List.ofFn p₂.2).drop n = s.take p₂.1.1 := by
          rw [← hov₂, ← hdrop, List.drop_drop]
          congr 1; rw [hlen2]; omega
        rw [← list_ofFn_take_eq p₂.2, ← htail, List.take_append_drop]
      have hfull1 : List.ofFn p₁.2 ++ s.drop p₁.1.1 =
          List.ofFn (fun i : Fin n => p₁.2 ⟨i.1, by have := (Finset.mem_Icc.mp p₁.1.2).1; omega⟩) ++ s := by
        rw [hv1, List.append_assoc, List.take_append_drop]
      have hfull2 : List.ofFn p₂.2 ++ s.drop p₂.1.1 =
          List.ofFn (fun i : Fin n => p₂.2 ⟨i.1, by have := (Finset.mem_Icc.mp p₂.1.2).1; omega⟩) ++ s := by
        rw [hv2, List.append_assoc, List.take_append_drop]
      have hfull_eq : List.ofFn p₁.2 ++ s.drop p₁.1.1 = List.ofFn p₂.2 ++ s.drop p₂.1.1 := by
        rw [hfull1, hfull2, heq]
      have hr_eq : p₁.1.1 = p₂.1.1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have htake : (List.ofFn p₂.2).take (n + p₁.1.1) = List.ofFn p₁.2 := by
            have h1 : (List.ofFn p₁.2 ++ s.drop p₁.1.1).take (n + p₁.1.1) = List.ofFn p₁.2 := by
              rw [← hlen1, List.take_left]
            have h2 : (List.ofFn p₂.2 ++ s.drop p₂.1.1).take (n + p₁.1.1) =
                (List.ofFn p₂.2).take (n + p₁.1.1) := by
              rw [List.take_append_of_le_length (by rw [hlen2]; omega)]
            rw [← h2, ← hfull_eq, h1]
          exact hfo₂.2 (n + p₁.1.1) (by rw [hlen2]; omega) (by rw [htake]; exact hfo₁.1)
        · have htake : (List.ofFn p₁.2).take (n + p₂.1.1) = List.ofFn p₂.2 := by
            have h1 : (List.ofFn p₂.2 ++ s.drop p₂.1.1).take (n + p₂.1.1) = List.ofFn p₂.2 := by
              rw [← hlen2, List.take_left]
            have h2 : (List.ofFn p₁.2 ++ s.drop p₁.1.1).take (n + p₂.1.1) =
                (List.ofFn p₁.2).take (n + p₂.1.1) := by
              rw [List.take_append_of_le_length (by rw [hlen1]; omega)]
            rw [← h2, hfull_eq, h1]
          exact hfo₁.2 (n + p₂.1.1) (by rw [hlen1]; omega) (by rw [htake]; exact hfo₂.1)
      cases p₁ with
      | mk r₁ v₁ =>
        cases p₂ with
        | mk r₂ v₂ =>
          have hr_sub : r₁ = r₂ := Subtype.ext hr_eq
          subst hr_sub
          congr 1
          have hlist_eq : List.ofFn v₁ = List.ofFn v₂ := by
            rw [hv1, hv2, heq]
          exact List.ofFn_injective hlist_eq
    · intro u hu
      have hnot : ¬ IsSubstring s (List.ofFn u) := (Finset.mem_filter.mp hu).2
      let P : ℕ → Prop := fun m => IsSubstring s ((List.ofFn u ++ s).take m)
      have hex : ∃ m, P m := by
        refine ⟨n + s.length, ?_⟩
        have : (List.ofFn u ++ s).take (n + s.length) = List.ofFn u ++ s := by
          rw [List.take_of_length_le (by simp)]
        rw [P, this]
        exact ⟨List.ofFn u, [], by simp⟩
      let m := Nat.find hex
      have hm_spec : IsSubstring s ((List.ofFn u ++ s).take m) := Nat.find_spec hex
      have hm_min : ∀ k < m, ¬ IsSubstring s ((List.ofFn u ++ s).take k) :=
        fun k hk => Nat.find_min hex hk
      have hm_le : m ≤ n + s.length := Nat.find_min' hex (by
        have : (List.ofFn u ++ s).take (n + s.length) = List.ofFn u ++ s := by
          rw [List.take_of_length_le (by simp)]
        rw [P, this]
        exact ⟨List.ofFn u, [], by simp⟩)
      have hm_gt : n < m := by
        by_contra hle
        push Not at hle
        have htake : (List.ofFn u ++ s).take m = (List.ofFn u).take m :=
          List.take_append_of_le_length (by simp [hle])
        rw [htake] at hm_spec
        have hsub : IsSubstring s (List.ofFn u) := by
          have : (List.ofFn u).take n = List.ofFn u := List.take_of_length_le (by simp)
          rw [← this]
          exact isSubstring_take_mono hle hm_spec
        exact hnot hsub
      let r : ℕ := m - n
      have hr_mem : r ∈ Finset.Icc 1 s.length := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hnr : n + r = m := by omega
      rcases ofFn_append_take_list u s (by omega : r ≤ s.length) with ⟨v, hv⟩
      have hv_eq_take : List.ofFn v = (List.ofFn u ++ s).take m := by
        rw [hv, ← hnr, List.take_append]
        have hlen : (List.ofFn u).length = n := List.length_ofFn
        rw [List.take_of_length_le (by omega), hlen]
        simp
      have hfo : FirstOcc s (List.ofFn v) := by
        refine ⟨by rw [hv_eq_take]; exact hm_spec, ?_⟩
        intro k hk
        rw [List.length_ofFn, hnr] at hk
        rw [hv_eq_take, List.take_take, Nat.min_eq_left (le_of_lt hk)]
        exact hm_min k hk
      have hov : s.drop (s.length - r) = s.take r := by
        have hdrop := firstOcc_drop_eq_self hfo
        have hlenv : (List.ofFn v).length = n + r := List.length_ofFn
        have h1 : (List.ofFn v).drop n = s.take r := by
          rw [hv]
          have : (List.ofFn u).length = n := List.length_ofFn
          rw [← this, List.drop_left]
        have h2 : (List.ofFn v).drop n = s.drop (s.length - r) := by
          have hsub : n = (List.ofFn v).length - s.length + (s.length - r) := by
            rw [hlenv]; omega
          conv_lhs => rw [hsub]
          rw [← List.drop_drop, hdrop]
        rw [← h2, h1]
      refine ⟨⟨⟨r, hr_mem⟩, v⟩, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hov, hfo⟩
      · apply List.ofFn_injective
        rw [← list_ofFn_take_eq v, hv]
        have hlen : (List.ofFn u).length = n := List.length_ofFn
        conv_lhs => rw [← hlen]
        exact List.take_left
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨_, hov, hfo⟩
      have hdrop := firstOcc_drop_eq_self hfo
      have hlen : (List.ofFn p.2).length = n + p.1.1 := List.length_ofFn
      have hr2 : p.1.1 ≤ s.length := (Finset.mem_Icc.mp p.1.2).2
      have htail : (List.ofFn p.2).drop n = s.take p.1.1 := by
        rw [← hov, ← hdrop, List.drop_drop]
        congr 1; rw [hlen]; omega
      have hfull : List.ofFn p.2 ++ s.drop p.1.1 =
          List.ofFn (fun i : Fin n => p.2 ⟨i.1, by have := (Finset.mem_Icc.mp p.1.2).1; omega⟩) ++ s := by
        have hv : List.ofFn p.2 =
            List.ofFn (fun i : Fin n => p.2 ⟨i.1, by have := (Finset.mem_Icc.mp p.1.2).1; omega⟩) ++
              s.take p.1.1 := by
          rw [← list_ofFn_take_eq p.2, ← htail, List.take_append_drop]
        rw [hv, List.append_assoc, List.take_append_drop]
      rw [hfull]
