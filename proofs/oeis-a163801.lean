import OMAStatements.S_oeis_a163801
import Mathlib

namespace OMA.A163801Proof

open OMA.S_oeis_a163801

private lemma rule_len_pos (k : Kind) : 1 ≤ (rule k).length := by
  cases k <;> decide

private lemma rule_len_odd (k : Kind) : (rule k).length % 2 = 1 := by
  cases k <;> decide

private lemma flatMap_prefix {l₁ l₂ : List Kind} (h : l₁ <+: l₂) :
    l₁.flatMap rule <+: l₂.flatMap rule := by
  rcases h with ⟨t, rfl⟩
  exact ⟨t.flatMap rule, by simp [List.flatMap_append]⟩

private lemma level_prefix (t : ℕ) : level t <+: level (t + 1) := by
  induction t with
  | zero => exact ⟨[.C, .X], rfl⟩
  | succ t ih => exact flatMap_prefix ih

private lemma level_prefix_le {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) : level t₁ <+: level t₂ := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (level_prefix _)

private lemma flatMap_rule_len_ge (l : List Kind) : l.length ≤ (l.flatMap rule).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have hx := rule_len_pos x
    omega

private lemma level_head_D (t : ℕ) : ∃ rest, level t = .D :: rest := by
  induction t with
  | zero => exact ⟨[], rfl⟩
  | succ t ih =>
    rcases ih with ⟨rest, hr⟩
    exact ⟨.C :: .X :: rest.flatMap rule, by simp [level, hr, rule]⟩

private lemma level_length_ge (t : ℕ) : t + 1 ≤ (level t).length := by
  induction t with
  | zero => simp [level]
  | succ t ih =>
    obtain ⟨rest, hr⟩ := level_head_D t
    have hge := flatMap_rule_len_ge rest
    have hlen : (level (t + 1)).length = 3 + (rest.flatMap rule).length := by
      simp [level, hr, rule]; omega
    have htlen : (level t).length = 1 + rest.length := by
      simp [hr]; omega
    omega

private def w (i : ℕ) : Kind :=
  (level i)[i]'(by have := level_length_ge i; omega)

private lemma getElem_of_prefix {α : Type*} {l₁ l₂ : List α} (h : l₁ <+: l₂)
    (i : ℕ) (hi : i < l₁.length) :
    l₁[i]'hi = l₂[i]'(lt_of_lt_of_le hi h.length_le) := by
  rcases h with ⟨t, rfl⟩
  exact (List.getElem_append_left hi).symm

private lemma generated_w : Generated w := by
  intro t i hi
  unfold w
  have hm1 := level_prefix_le (le_max_left i t)
  have hm2 := level_prefix_le (le_max_right i t)
  have h1 := getElem_of_prefix hm1 i (by have := level_length_ge i; omega)
  have h2 := getElem_of_prefix hm2 i hi
  exact h1.trans h2.symm

private lemma boundary_step (i : ℕ) :
    boundary w (i + 1) = boundary w i + (rule (w i)).length := rfl

private lemma boundary_strictMono : StrictMono (boundary w) := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  rw [boundary_step]
  have := rule_len_pos (w i)
  omega

private lemma boundary_le_iff {i j : ℕ} : boundary w i ≤ boundary w j ↔ i ≤ j :=
  boundary_strictMono.le_iff_le

private lemma boundary_lt_iff {i j : ℕ} : boundary w i < boundary w j ↔ i < j :=
  boundary_strictMono.lt_iff_lt

private lemma boundary_ge (i : ℕ) : i ≤ boundary w i := by
  induction i with
  | zero => simp [boundary]
  | succ i ih =>
    rw [boundary_step]
    have := rule_len_pos (w i)
    omega

private lemma boundary_mod_two (i : ℕ) : boundary w i % 2 = i % 2 := by
  induction i with
  | zero => simp [boundary]
  | succ i ih =>
    rw [boundary_step]
    have hodd := rule_len_odd (w i)
    omega

private lemma take_flatMap_len (t i : ℕ) (hi : i ≤ (level t).length) :
    (((level t).take i).flatMap rule).length = boundary w i := by
  induction i with
  | zero => simp [boundary]
  | succ i ih =>
    have hi' : i < (level t).length := by omega
    have htake : (level t).take (i + 1) = (level t).take i ++ [(level t)[i]'hi'] :=
      List.take_succ_eq_append_getElem hi'
    rw [htake, List.flatMap_append, List.length_append, ih (by omega)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [← generated_w t i hi', boundary_step]

private lemma w_block (i j : ℕ) (hj : j < (rule (w i)).length) :
    w (boundary w i + j) = (rule (w i))[j]'hj := by
  let t := i + 1
  have hit : i < (level t).length := by
    have := level_length_ge t
    omega
  have hsplit : level t = (level t).take i ++ (level t)[i]'hit :: (level t).drop (i + 1) := by
    have h1 := List.take_append_drop i (level t)
    have h2 : (level t).drop i = (level t)[i]'hit :: (level t).drop (i + 1) :=
      List.drop_eq_getElem_cons hit
    rw [← h2, h1]
  have hlev : level (t + 1) =
      ((level t).take i).flatMap rule ++ (rule (w i) ++ ((level t).drop (i + 1)).flatMap rule) := by
    change (level t).flatMap rule = _
    conv_lhs => rw [hsplit]
    simp only [List.flatMap_append, List.flatMap_cons, ← generated_w t i hit]
  have hlen1 : (((level t).take i).flatMap rule).length = boundary w i :=
    take_flatMap_len t i (by omega)
  have hidx : boundary w i + j < (level (t + 1)).length := by
    rw [hlev, List.length_append, List.length_append, hlen1]
    omega
  rw [generated_w (t + 1) (boundary w i + j) hidx]
  have heq : (level (t + 1))[boundary w i + j]'hidx =
      ((((level t).take i).flatMap rule) ++ (rule (w i) ++ ((level t).drop (i + 1)).flatMap rule))[boundary w i + j]'(by rwa [← hlev]) := by
    congr 1
  rw [heq]
  have hge : (((level t).take i).flatMap rule).length ≤ boundary w i + j := by omega
  rw [List.getElem_append_right hge]
  have hsub : boundary w i + j - (((level t).take i).flatMap rule).length = j := by omega
  simp only [hsub]
  rw [List.getElem_append_left hj]

private lemma exists_unique_block (j : ℕ) :
    ∃! i : ℕ, boundary w i ≤ j ∧ j < boundary w (i + 1) := by
  have hex : ∃ i : ℕ, boundary w i ≤ j ∧ j < boundary w (i + 1) := by
    induction j with
    | zero =>
      refine ⟨0, by simp [boundary], ?_⟩
      rw [boundary_step]
      have := rule_len_pos (w 0)
      simp only [boundary]
      omega
    | succ j ih =>
      rcases ih with ⟨i, h1, h2⟩
      by_cases hlt : j + 1 < boundary w (i + 1)
      · exact ⟨i, by omega, hlt⟩
      · have heq : j + 1 = boundary w (i + 1) := by omega
        refine ⟨i + 1, by omega, ?_⟩
        rw [boundary_step]
        have := rule_len_pos (w (i + 1))
        omega
  rcases hex with ⟨i, hi1, hi2⟩
  refine ⟨i, ⟨hi1, hi2⟩, ?_⟩
  intro i' ⟨hi'1, hi'2⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : i' + 1 ≤ i := by omega
    have hb : boundary w (i' + 1) ≤ boundary w i := boundary_le_iff.mpr hle
    omega
  · have hle : i + 1 ≤ i' := by omega
    have hb : boundary w (i + 1) ≤ boundary w i' := boundary_le_iff.mpr hle
    omega

private lemma w_zero : w 0 = .D := by
  have h := generated_w 0 0 (by simp [level])
  simpa [level] using h

private lemma w_parity : ∀ m : ℕ,
    (m % 2 = 1 → w m = .C) ∧ (m % 2 = 0 → w m = .D ∨ w m = .X) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      exact ⟨by omega, fun _ => Or.inl w_zero⟩
    · obtain ⟨i, ⟨hi1, hi2⟩, _⟩ := exists_unique_block m
      set r := m - boundary w i
      have hr : r < (rule (w i)).length := by
        rw [boundary_step] at hi2
        omega
      have hwb : w m = (rule (w i))[r]'hr := by
        have hm_eq : boundary w i + r = m := by omega
        rw [← hm_eq]
        exact w_block i r hr
      have him : i < m := by
        have hbi := boundary_ge i
        by_cases hi0 : i = 0
        · omega
        · have hw0 : boundary w 0 = 0 := rfl
          have hw1 : boundary w 1 = 3 := by
            rw [boundary_step, w_zero]; rfl
          have hbge : i + 2 ≤ boundary w i := by
            have : ∀ k, 1 ≤ k → k + 2 ≤ boundary w k := by
              intro k hk
              induction k with
              | zero => omega
              | succ k ihk =>
                by_cases hk0 : k = 0
                · subst hk0; exact le_of_eq (by rw [show 0 + 1 = 1 from rfl, hw1])
                · have := ihk (by omega)
                  rw [boundary_step]
                  have := rule_len_pos (w k)
                  omega
            exact this i (by omega)
          omega
      have hpar := boundary_mod_two i
      have hih := ih i him
      by_cases hip : i % 2 = 1
      · have hwi : w i = .C := hih.1 hip
        have hr0 : r = 0 := by rw [hwi] at hr; simp [rule] at hr; omega
        have hm_odd : m % 2 = 1 := by omega
        constructor
        · intro _; rw [hwb]; simp [hwi, hr0, rule]
        · intro h0; omega
      · have hip0 : i % 2 = 0 := by omega
        rcases hih.2 hip0 with hwi | hwi
        · have hrlt : r < 3 := by rw [hwi] at hr; simp [rule] at hr; exact hr
          have hrc : r = 0 ∨ r = 1 ∨ r = 2 := by omega
          rcases hrc with hr0 | hr1 | hr2
          · constructor
            · intro h1; omega
            · intro _; left; rw [hwb]; simp [hwi, hr0, rule]
          · constructor
            · intro _; rw [hwb]; simp [hwi, hr1, rule]
            · intro h0; omega
          · constructor
            · intro h1; omega
            · intro _; right; rw [hwb]; simp [hwi, hr2, rule]
        · have hr0 : r = 0 := by rw [hwi] at hr; simp [rule] at hr; omega
          constructor
          · intro h1; omega
          · intro _; left; rw [hwb]; simp [hwi, hr0, rule]

private lemma w_odd (k : ℕ) : w (2 * k + 1) = .C :=
  (w_parity (2 * k + 1)).1 (by omega)

private lemma w_even (k : ℕ) : w (2 * k) = .D ∨ w (2 * k) = .X :=
  (w_parity (2 * k)).2 (by omega)

private lemma w_eq_D_iff (m : ℕ) : w m = .D ↔ ∃ k : ℕ, m = boundary w (2 * k) := by
  constructor
  · intro hD
    obtain ⟨i, ⟨hi1, hi2⟩, _⟩ := exists_unique_block m
    set r := m - boundary w i
    have hr : r < (rule (w i)).length := by
      rw [boundary_step] at hi2
      omega
    have hwb : w m = (rule (w i))[r]'hr := by
      have hm_eq : boundary w i + r = m := by omega
      rw [← hm_eq]
      exact w_block i r hr
    by_cases hip : i % 2 = 1
    · have hwi : w i = .C := (w_parity i).1 hip
      have hr0 : r = 0 := by rw [hwi] at hr; simp [rule] at hr; omega
      rw [hwb] at hD
      simp [hwi, hr0, rule] at hD
    · have hip0 : i % 2 = 0 := by omega
      have hwi := (w_parity i).2 hip0
      rcases hwi with hwi | hwi
      · have hrlt : r < 3 := by rw [hwi] at hr; simp [rule] at hr; exact hr
        have hr0 : r = 0 := by
          have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
          rcases this with h0 | h1 | h2
          · exact h0
          · rw [hwb] at hD; simp [hwi, h1, rule] at hD
          · rw [hwb] at hD; simp [hwi, h2, rule] at hD
        exact ⟨i / 2, by rw [show 2 * (i / 2) = i by omega]; omega⟩
      · have hr0 : r = 0 := by rw [hwi] at hr; simp [rule] at hr; omega
        exact ⟨i / 2, by rw [show 2 * (i / 2) = i by omega]; omega⟩
  · rintro ⟨k, rfl⟩
    have hwk := w_even k
    have h0 : 0 < (rule (w (2 * k))).length := rule_len_pos _
    have hwb := w_block (2 * k) 0 h0
    simp only [add_zero] at hwb
    rw [hwb]
    rcases hwk with hwk | hwk <;> simp [hwk, rule]

private lemma boundary_even_succ (k : ℕ) :
    boundary w (2 * k + 2) = boundary w (2 * k + 1) + 1 := by
  rw [boundary_step, w_odd k]
  rfl

private lemma boundary_boundary_even_succ (k : ℕ) :
    boundary w (boundary w (2 * k + 2)) = boundary w (boundary w (2 * k + 1)) + 1 := by
  rw [boundary_even_succ k, boundary_step]
  have hodd : boundary w (2 * k + 1) % 2 = 1 := by
    rw [boundary_mod_two]; omega
  have hwc : w (boundary w (2 * k + 1)) = .C := (w_parity _).1 hodd
  rw [hwc]
  rfl

private lemma gap_iff_double_boundary (t : ℕ) (ht : 1 ≤ t) :
    (¬ ∃ m : ℕ, t + 2 = boundary w (m + 1)) ↔
      ∃ r : ℕ, t = boundary w (boundary w (r + 1)) := by
  constructor
  · intro hnot
    obtain ⟨m, ⟨hm1, hm2⟩, _⟩ := exists_unique_block (t + 2)
    have hne : t + 2 ≠ boundary w m := by
      cases m with
      | zero => simp only [boundary]; omega
      | succ m' => intro heq; exact hnot ⟨m', heq⟩
    have hgt : boundary w m < t + 2 := by omega
    rw [boundary_step] at hm2
    have hlen : 2 ≤ (rule (w m)).length := by omega
    have hwD : w m = .D := by
      cases hwm : w m with
      | D => rfl
      | C => rw [hwm] at hlen; simp [rule] at hlen
      | X => rw [hwm] at hlen; simp [rule] at hlen
    have hlen3 : (rule (w m)).length = 3 := by rw [hwD]; rfl
    obtain ⟨k, hk⟩ := (w_eq_D_iff m).mp hwD
    have hkpos : 1 ≤ k := by
      by_contra hk0
      have hk0' : k = 0 := by omega
      subst hk0'
      have hm0 : m = 0 := by simpa [boundary] using hk
      subst hm0
      simp only [boundary] at hm2
      omega
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have h2k : 2 * (k' + 1) = 2 * k' + 2 := by omega
    rw [h2k] at hk
    have ht_cases : t = boundary w m - 1 ∨ t = boundary w m := by omega
    rcases ht_cases with ht1 | ht2
    · refine ⟨2 * k', ?_⟩
      have hbb := boundary_boundary_even_succ k'
      rw [hk] at ht1
      omega
    · refine ⟨2 * k' + 1, ?_⟩
      rw [hk] at ht2
      exact ht2
  · rintro ⟨r, rfl⟩
    rintro ⟨m, hm⟩
    have hrc : r % 2 = 0 ∨ r % 2 = 1 := by omega
    rcases hrc with h0 | h1
    · set k := r / 2
      have hr_eq : r + 1 = 2 * k + 1 := by omega
      rw [hr_eq] at hm
      have hbb := boundary_boundary_even_succ k
      have hwD : w (boundary w (2 * k + 2)) = .D :=
        (w_eq_D_iff _).mpr ⟨k + 1, by ring_nf⟩
      have hstep : boundary w (boundary w (2 * k + 2) + 1) =
          boundary w (boundary w (2 * k + 2)) + 3 := by
        rw [boundary_step, hwD]; rfl
      have hlt1 : boundary w (boundary w (2 * k + 2)) < boundary w (m + 1) := by omega
      have hlt2 : boundary w (m + 1) < boundary w (boundary w (2 * k + 2) + 1) := by omega
      have h1' : boundary w (2 * k + 2) < m + 1 := boundary_lt_iff.mp hlt1
      have h2' : m + 1 < boundary w (2 * k + 2) + 1 := boundary_lt_iff.mp hlt2
      omega
    · set k := r / 2
      have hr_eq : r + 1 = 2 * k + 2 := by omega
      rw [hr_eq] at hm
      have hwD : w (boundary w (2 * k + 2)) = .D :=
        (w_eq_D_iff _).mpr ⟨k + 1, by ring_nf⟩
      have hstep : boundary w (boundary w (2 * k + 2) + 1) =
          boundary w (boundary w (2 * k + 2)) + 3 := by
        rw [boundary_step, hwD]; rfl
      have hlt1 : boundary w (boundary w (2 * k + 2)) < boundary w (m + 1) := by omega
      have hlt2 : boundary w (m + 1) < boundary w (boundary w (2 * k + 2) + 1) := by omega
      have h1' : boundary w (2 * k + 2) < m + 1 := boundary_lt_iff.mp hlt1
      have h2' : m + 1 < boundary w (2 * k + 2) + 1 := boundary_lt_iff.mp hlt2
      omega

-- Define a from w via exists_unique_block

private noncomputable def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | j + 2 => Classical.choose (exists_unique_block j) + 2

private lemma a_iff (i j : ℕ) :
    a (j + 2) = i + 2 ↔ boundary w i ≤ j ∧ j < boundary w (i + 1) := by
  change Classical.choose (exists_unique_block j) + 2 = i + 2 ↔ _
  have hspec := Classical.choose_spec (exists_unique_block j)
  constructor
  · intro heq
    have hi : Classical.choose (exists_unique_block j) = i := by omega
    rw [← hi]
    exact hspec.1
  · intro h
    have hi : i = Classical.choose (exists_unique_block j) := hspec.2 i h
    omega

private lemma a_two : a 2 = 2 := by
  rw [a_iff 0 0]
  refine ⟨by simp [boundary], ?_⟩
  rw [boundary_step, w_zero]
  simp [boundary, rule]

private lemma a_three : a 3 = 2 := by
  rw [a_iff 0 1]
  refine ⟨by simp [boundary], ?_⟩
  rw [boundary_step, w_zero]
  simp [boundary, rule]

private lemma a_four : a 4 = 2 := by
  rw [a_iff 0 2]
  refine ⟨by simp [boundary], ?_⟩
  rw [boundary_step, w_zero]
  simp [boundary, rule]

private lemma a_step (j : ℕ) :
    (a (j + 3) = a (j + 2) + 1 ∧ ∃ i, j + 1 = boundary w (i + 1)) ∨
    (a (j + 3) = a (j + 2) ∧ ¬ ∃ i, j + 1 = boundary w (i + 1)) := by
  obtain ⟨i, ⟨h1, h2⟩, _⟩ := exists_unique_block j
  have ha : a (j + 2) = i + 2 := (a_iff i j).mpr ⟨h1, h2⟩
  by_cases heq : j + 1 = boundary w (i + 1)
  · left
    have ha' : a (j + 3) = i + 3 := by
      rw [show j + 3 = (j + 1) + 2 from rfl, a_iff (i + 1) (j + 1)]
      refine ⟨by omega, ?_⟩
      rw [boundary_step]
      have := rule_len_pos (w (i + 1))
      omega
    exact ⟨by omega, ⟨i, heq⟩⟩
  · right
    have ha' : a (j + 3) = i + 2 := by
      rw [show j + 3 = (j + 1) + 2 from rfl, a_iff i (j + 1)]
      exact ⟨by omega, by omega⟩
    refine ⟨by omega, ?_⟩
    rintro ⟨k, hk⟩
    have hlt1 : boundary w i < boundary w (k + 1) := by omega
    have hlt2 : boundary w (k + 1) < boundary w (i + 1) := by omega
    have h1' : i < k + 1 := boundary_lt_iff.mp hlt1
    have h2' : k + 1 < i + 1 := boundary_lt_iff.mp hlt2
    omega

private lemma a_comp_step (j : ℕ) :
    (a (a (j + 3)) = a (a (j + 2)) + 1 ∧ ∃ r, j + 1 = boundary w (boundary w (r + 1))) ∨
    (a (a (j + 3)) = a (a (j + 2)) ∧ ¬ ∃ r, j + 1 = boundary w (boundary w (r + 1))) := by
  rcases a_step j with ⟨hinc, ⟨i, hi⟩⟩ | ⟨heq, hnot⟩
  · have ha : a (j + 2) = i + 2 := by
      rw [a_iff i j]
      refine ⟨?_, by omega⟩
      have hstep := boundary_step i
      have := rule_len_pos (w i)
      omega
    rw [hinc, ha]
    rcases a_step i with ⟨hinc2, ⟨r, hr⟩⟩ | ⟨heq2, hnot2⟩
    · left
      exact ⟨hinc2, ⟨r, by rw [hi, hr]⟩⟩
    · right
      refine ⟨heq2, ?_⟩
      rintro ⟨r, hr⟩
      have hbi : boundary w (i + 1) = boundary w (boundary w (r + 1)) := by omega
      have heq_i : i + 1 = boundary w (r + 1) := boundary_strictMono.injective hbi
      exact hnot2 ⟨r, heq_i⟩
  · right
    refine ⟨by rw [heq], ?_⟩
    rintro ⟨r, hr⟩
    exact hnot ⟨boundary w (r + 1) - 1, by
      have hpos : 1 ≤ boundary w (r + 1) := by
        have := boundary_ge (r + 1); omega
      have : boundary w (r + 1) - 1 + 1 = boundary w (r + 1) := by omega
      rw [this]; exact hr⟩

private lemma a_sum_eq (n : ℕ) : a (n + 2) + a (a n) = n + 2 := by
  have ha0 : a 0 = 0 := rfl
  have ha1 : a 1 = 1 := rfl
  induction n with
  | zero => rw [ha0, ha0, a_two]
  | succ n ih =>
    cases n with
    | zero => rw [ha1, ha1, a_three]
    | succ n' =>
      cases n' with
      | zero => rw [a_four, a_two, a_two]
      | succ j =>
        change a (j + 5) + a (a (j + 3)) = j + 5
        change a (j + 4) + a (a (j + 2)) = j + 4 at ih
        rcases a_step (j + 2) with ⟨h1, hex1⟩ | ⟨h1, hnot1⟩
        · change a (j + 5) = a (j + 4) + 1 at h1
          rcases a_comp_step j with ⟨h2, hex2⟩ | ⟨h2, hnot2⟩
          · have hcontra := (gap_iff_double_boundary (j + 1) (by omega)).mpr hex2
            exact absurd hex1 hcontra
          · omega
        · change a (j + 5) = a (j + 4) at h1
          rcases a_comp_step j with ⟨h2, hex2⟩ | ⟨h2, hnot2⟩
          · omega
          · have hex2 := (gap_iff_double_boundary (j + 1) (by omega)).mp hnot1
            exact absurd hex2 hnot2

private lemma isPlatt_a : IsPlatt a := by
  refine ⟨rfl, rfl, fun n => ?_⟩
  have h := a_sum_eq n
  omega

private lemma a_le (n : ℕ) : a n ≤ n := by
  cases n with
  | zero => simp [a]
  | succ n =>
    cases n with
    | zero => simp [a]
    | succ j =>
      obtain ⟨i, ⟨h1, h2⟩, _⟩ := exists_unique_block j
      have ha : a (j + 2) = i + 2 := (a_iff i j).mpr ⟨h1, h2⟩
      have hbi := boundary_ge i
      change a (j + 2) ≤ j + 2
      omega

private lemma isPlatt_unique (b : ℕ → ℕ) (hb : IsPlatt b) : b = a := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [hb.1]; rfl
    | succ n =>
      cases n with
      | zero => rw [hb.2.1]; rfl
      | succ m =>
        rw [hb.2.2 m, isPlatt_a.2.2 m]
        have hm1 : b m = a m := ih m (by omega)
        have ham : a m ≤ m := a_le m
        have hm2 : b (b m) = a (a m) := by
          rw [hm1]
          exact ih (a m) (by omega)
        rw [hm2]

theorem result : Statement := by
  refine ⟨a, w, isPlatt_a, isPlatt_unique, a_two, generated_w, a_iff, w_block⟩

end OMA.A163801Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a163801.main :=
  OMA.A163801Proof.result
