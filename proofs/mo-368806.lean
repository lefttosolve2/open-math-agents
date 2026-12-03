import OMAStatements.S_mo_368806
import Mathlib

open OMA.S_mo_368806
open scoped Classical

private lemma wordProb_append {α : Type} (D : α → ℝ) (u v : List α) :
    wordProb D (u ++ v) = wordProb D u * wordProb D v := by
  simp [wordProb, List.map_append, List.prod_append]

private lemma wordProb_ofFn {α : Type} (D : α → ℝ) {n : ℕ} (w : Fin n → α) :
    wordProb D (List.ofFn w) = ∏ i : Fin n, D (w i) := by
  unfold wordProb
  rw [List.map_ofFn]
  exact List.prod_ofFn

private lemma sum_prod_eq_one {α : Type} [Fintype α] (D : α → ℝ) (hsum : ∑ a, D a = 1) (n : ℕ) :
    ∑ w : Fin n → α, ∏ i : Fin n, D (w i) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin n) (a : α) => D a)]
  simp [hsum]

private lemma isSubstring_mono_append {α : Type} {s u v : List α} (h : IsSubstring s u) :
    IsSubstring s (u ++ v) := by
  rcases h with ⟨p, q, rfl⟩
  exact ⟨p, q ++ v, by simp [List.append_assoc]⟩

private lemma isSubstring_take_mono {α : Type} {s t : List α} {a b : ℕ} (hab : a ≤ b)
    (h : IsSubstring s (t.take a)) : IsSubstring s (t.take b) := by
  have hsplit : t.take b = t.take a ++ (t.take b).drop a := by
    have : (t.take b).take a = t.take a := by
      rw [List.take_take, Nat.min_eq_left hab]
    rw [← this, List.take_append_drop]
  rw [hsplit]
  exact isSubstring_mono_append h

private lemma isSubstring_len_le {α : Type} {s t : List α} (h : IsSubstring s t) :
    s.length ≤ t.length := by
  rcases h with ⟨p, q, rfl⟩
  simp; omega

private lemma list_take_append_of_len {α : Type} {a b : List α} {n : ℕ} (h : a.length = n) :
    (a ++ b).take n = a := by
  subst h
  exact List.take_left

private lemma list_drop_append_of_len {α : Type} {a b : List α} {n : ℕ} (h : a.length = n) :
    (a ++ b).drop n = b := by
  subst h
  exact List.drop_left

private def FirstOcc {α : Type} (s t : List α) : Prop :=
  IsSubstring s t ∧ ∀ m < t.length, ¬ IsSubstring s (t.take m)

private lemma firstOcc_iff_take_pred {α : Type} {s t : List α} (ht : 0 < t.length) :
    FirstOcc s t ↔ IsSubstring s t ∧ ¬ IsSubstring s (t.take (t.length - 1)) := by
  constructor
  · rintro ⟨hsub, hmin⟩
    exact ⟨hsub, hmin (t.length - 1) (by omega)⟩
  · rintro ⟨hsub, hnot⟩
    refine ⟨hsub, fun m hm htake => hnot (isSubstring_take_mono (by omega) htake)⟩

private lemma firstOcc_ends_with {α : Type} {s t : List α} (h : FirstOcc s t) :
    ∃ p : List α, t = p ++ s := by
  rcases h with ⟨⟨p, q, hEq⟩, hmin⟩
  cases q with
  | nil => exact ⟨p, by simpa using hEq⟩
  | cons a q' =>
    exfalso
    have hlt : (p ++ s).length < t.length := by
      rw [hEq]; simp
    have htake : t.take (p ++ s).length = p ++ s := by
      rw [hEq, List.take_left]
    apply hmin (p ++ s).length hlt
    rw [htake]
    exact ⟨p, [], by simp⟩

private lemma firstOcc_drop_eq_self {α : Type} {s t : List α} (h : FirstOcc s t) :
    t.drop (t.length - s.length) = s := by
  rcases firstOcc_ends_with h with ⟨p, rfl⟩
  have hlen : (p ++ s).length - s.length = p.length := by simp
  rw [hlen, List.drop_left]

private lemma firstOcc_drop_tail {α : Type} {s t : List α} {n r : ℕ}
    (hfo : FirstOcc s t) (hlen : t.length = n + r) (hr : r ≤ s.length)
    (hov : s.drop (s.length - r) = s.take r) :
    t.drop n = s.take r := by
  have hdrop := firstOcc_drop_eq_self hfo
  have hsle : s.length ≤ t.length := isSubstring_len_le hfo.1
  have hn : n = (t.length - s.length) + (s.length - r) := by omega
  rw [← hov, hn, ← List.drop_drop, hdrop]

private lemma list_ofFn_snoc {α : Type} {n : ℕ} (u : Fin n → α) (a : α) :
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
      subst i
      rw [List.getElem_append_right (by simp)]
      have : (⟨n, hi1⟩ : Fin (n + 1)) = Fin.last n := rfl
      rw [this, Fin.snoc_last]
      simp

private noncomputable def firstOccProb {α : Type} [Fintype α] (D : α → ℝ) (s : List α) (m : ℕ) : ℝ :=
  ∑ w : Fin m → α, if FirstOcc s (List.ofFn w) then ∏ i : Fin m, D (w i) else 0

private lemma substringProb_succ_sub {α : Type} [Fintype α] (D : α → ℝ)
    (hsum : ∑ a, D a = 1) (s : List α) (m : ℕ) :
    substringProb D s (m + 1) - substringProb D s m = firstOccProb D s (m + 1) := by
  let e : (Fin m → α) × α ≃ (Fin (m + 1) → α) :=
    { toFun := fun p => Fin.snoc p.1 p.2
      invFun := fun w => (Fin.init w, w (Fin.last m))
      left_inv := fun ⟨u, a⟩ => Prod.ext (by ext i; simp) (by simp)
      right_inv := fun w => Fin.snoc_init_self w }
  have hsub_succ : substringProb D s (m + 1) =
      ∑ u : Fin m → α, ∑ a : α,
        if IsSubstring s (List.ofFn u ++ [a]) then (∏ i : Fin m, D (u i)) * D a else 0 := by
    unfold substringProb
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a _ => ?_
    dsimp only [e, Equiv.coe_fn_mk]
    simp only [list_ofFn_snoc, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  have hsub_m : substringProb D s m =
      ∑ u : Fin m → α, ∑ a : α,
        if IsSubstring s (List.ofFn u) then (∏ i : Fin m, D (u i)) * D a else 0 := by
    unfold substringProb
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : IsSubstring s (List.ofFn u)
    · simp only [hu, ↓reduceIte, ← Finset.mul_sum, hsum, mul_one]
    · simp [hu]
  have hfirst : firstOccProb D s (m + 1) =
      ∑ u : Fin m → α, ∑ a : α,
        if IsSubstring s (List.ofFn u ++ [a]) ∧ ¬ IsSubstring s (List.ofFn u)
        then (∏ i : Fin m, D (u i)) * D a else 0 := by
    unfold firstOccProb
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a _ => ?_
    dsimp only [e, Equiv.coe_fn_mk]
    simp only [list_ofFn_snoc, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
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

private lemma list_ofFn_eq_append {α : Type} {n k : ℕ} (w : Fin (n + k) → α) :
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

private lemma list_ofFn_take_eq {α : Type} {n k : ℕ} (w : Fin (n + k) → α) :
    (List.ofFn w).take n = List.ofFn (fun i : Fin n => w ⟨i.1, by omega⟩) := by
  rw [list_ofFn_eq_append w]
  exact list_take_append_of_len List.length_ofFn

private lemma ofFn_append_take_list {α : Type} {n r : ℕ} (u : Fin n → α) (s : List α)
    (hr : r ≤ s.length) :
    ∃ v : Fin (n + r) → α, List.ofFn v = List.ofFn u ++ s.take r := by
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
  intro α _ _ D s _ hsum hslen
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
        ∑ u : Fin n → α, if ¬ IsSubstring s (List.ofFn u) then ∏ i : Fin n, D (u i) else 0 := by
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
          ∑ v : Fin (n + r) → α,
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
    let S_left : Finset (Fin n → α) :=
      Finset.univ.filter (fun u : Fin n → α => ¬ IsSubstring s (List.ofFn u))
    have hL : (∑ u : Fin n → α,
        (if ¬ IsSubstring s (List.ofFn u) then ∏ i : Fin n, D (u i) else 0) * wordProb D s) =
        ∑ u ∈ S_left, wordProb D (List.ofFn u ++ s) := by
      symm
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : ¬ IsSubstring s (List.ofFn u)
      · simp [hu, wordProb_append, wordProb_ofFn]
      · simp [hu]
    rw [hL]
    let S_right : Finset (Σ r : Finset.Icc 1 s.length, (Fin (n + r.1) → α)) :=
      Finset.univ.filter (fun p =>
        s.drop (s.length - p.1.1) = s.take p.1.1 ∧ FirstOcc s (List.ofFn p.2))
    have hR : (∑ r ∈ Finset.Icc 1 s.length,
        ∑ v : Fin (n + r) → α,
          if s.drop (s.length - r) = s.take r ∧ FirstOcc s (List.ofFn v) then
            (∏ i : Fin (n + r), D (v i)) * wordProb D (s.drop r)
          else 0) =
        ∑ p ∈ S_right, wordProb D (List.ofFn p.2 ++ s.drop p.1.1) := by
      symm
      rw [Finset.sum_filter, Fintype.sum_sigma]
      dsimp only
      conv_rhs => rw [← Finset.sum_coe_sort (Finset.Icc 1 s.length)]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun v _ => ?_
      by_cases hp : s.drop (s.length - r.1) = s.take r.1 ∧ FirstOcc s (List.ofFn v)
      · simp [hp, wordProb_append, wordProb_ofFn]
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
      have htail1 : (List.ofFn p₁.2).drop n = s.take p₁.1.1 :=
        firstOcc_drop_tail hfo₁ hlen1 (Finset.mem_Icc.mp p₁.1.2).2 hov₁
      have htail2 : (List.ofFn p₂.2).drop n = s.take p₂.1.1 :=
        firstOcc_drop_tail hfo₂ hlen2 (Finset.mem_Icc.mp p₂.1.2).2 hov₂
      have hv1 : List.ofFn p₁.2 =
          List.ofFn (fun i : Fin n => p₁.2 ⟨i.1, by have := (Finset.mem_Icc.mp p₁.1.2).1; omega⟩) ++
            s.take p₁.1.1 := by
        rw [← list_ofFn_take_eq p₁.2, ← htail1, List.take_append_drop]
      have hv2 : List.ofFn p₂.2 =
          List.ofFn (fun i : Fin n => p₂.2 ⟨i.1, by have := (Finset.mem_Icc.mp p₂.1.2).1; omega⟩) ++
            s.take p₂.1.1 := by
        rw [← list_ofFn_take_eq p₂.2, ← htail2, List.take_append_drop]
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
            have h1 : (List.ofFn p₁.2 ++ s.drop p₁.1.1).take (n + p₁.1.1) = List.ofFn p₁.2 :=
              list_take_append_of_len hlen1
            have h2 : (List.ofFn p₂.2 ++ s.drop p₂.1.1).take (n + p₁.1.1) =
                (List.ofFn p₂.2).take (n + p₁.1.1) :=
              List.take_append_of_le_length (by rw [hlen2]; omega)
            rw [← h2, ← hfull_eq, h1]
          exact hfo₂.2 (n + p₁.1.1) (by rw [hlen2]; omega) (by rw [htake]; exact hfo₁.1)
        · have htake : (List.ofFn p₁.2).take (n + p₂.1.1) = List.ofFn p₂.2 := by
            have h1 : (List.ofFn p₂.2 ++ s.drop p₂.1.1).take (n + p₂.1.1) = List.ofFn p₂.2 :=
              list_take_append_of_len hlen2
            have h2 : (List.ofFn p₁.2 ++ s.drop p₁.1.1).take (n + p₂.1.1) =
                (List.ofFn p₁.2).take (n + p₂.1.1) :=
              List.take_append_of_le_length (by rw [hlen1]; omega)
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
      have hfull_P : P (n + s.length) := by
        dsimp only [P]
        have : (List.ofFn u ++ s).take (n + s.length) = List.ofFn u ++ s := by
          rw [List.take_of_length_le (by simp)]
        rw [this]
        exact ⟨List.ofFn u, [], by simp⟩
      have hex : ∃ m, P m := ⟨n + s.length, hfull_P⟩
      let m := Nat.find hex
      have hm_spec : IsSubstring s ((List.ofFn u ++ s).take m) := Nat.find_spec hex
      have hm_min : ∀ k < m, ¬ IsSubstring s ((List.ofFn u ++ s).take k) :=
        fun k hk => Nat.find_min hex hk
      have hm_le : m ≤ n + s.length := Nat.find_min' hex hfull_P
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
        rw [hv, ← hnr, List.take_append, List.length_ofFn, Nat.add_sub_cancel_left]
        congr 1
        exact (List.take_of_length_le (by simp)).symm
      have hfo : FirstOcc s (List.ofFn v) := by
        refine ⟨by rw [hv_eq_take]; exact hm_spec, ?_⟩
        intro k hk
        rw [List.length_ofFn, hnr] at hk
        rw [hv_eq_take, List.take_take, Nat.min_eq_left (le_of_lt hk)]
        exact hm_min k hk
      have hov : s.drop (s.length - r) = s.take r := by
        have hdrop := firstOcc_drop_eq_self hfo
        have hlenv : (List.ofFn v).length = n + r := List.length_ofFn
        have hsle : s.length ≤ n + r := by
          have := isSubstring_len_le hfo.1
          rwa [hlenv] at this
        have h1 : (List.ofFn v).drop n = s.take r := by
          rw [hv]
          exact list_drop_append_of_len List.length_ofFn
        have h2 : (List.ofFn v).drop n = s.drop (s.length - r) := by
          have hsub : (List.ofFn v).drop n =
              (List.ofFn v).drop (((List.ofFn v).length - s.length) + (s.length - r)) := by
            congr 1; rw [hlenv]; omega
          rw [hsub, ← List.drop_drop, hdrop]
        rw [← h2, h1]
      refine ⟨⟨⟨r, hr_mem⟩, v⟩, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hov, hfo⟩
      · apply List.ofFn_injective
        rw [← list_ofFn_take_eq v, hv]
        exact list_take_append_of_len List.length_ofFn
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨_, hov, hfo⟩
      have hlen : (List.ofFn p.2).length = n + p.1.1 := List.length_ofFn
      have htail : (List.ofFn p.2).drop n = s.take p.1.1 :=
        firstOcc_drop_tail hfo hlen (Finset.mem_Icc.mp p.1.2).2 hov
      have hfull : List.ofFn p.2 ++ s.drop p.1.1 =
          List.ofFn (fun i : Fin n => p.2 ⟨i.1, by have := (Finset.mem_Icc.mp p.1.2).1; omega⟩) ++ s := by
        have hv : List.ofFn p.2 =
            List.ofFn (fun i : Fin n => p.2 ⟨i.1, by have := (Finset.mem_Icc.mp p.1.2).1; omega⟩) ++
              s.take p.1.1 := by
          rw [← list_ofFn_take_eq p.2, ← htail, List.take_append_drop]
        rw [hv, List.append_assoc, List.take_append_drop]
      rw [hfull]
