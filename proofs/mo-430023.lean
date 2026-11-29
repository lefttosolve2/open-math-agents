import OMAStatements.S_mo_430023

-- Credit: @dogaozden

namespace OMA.P_mo_430023

open OMA.S_mo_430023

theorem dists_cons2 (a b : ℕ) (t : List ℕ) :
    dists 3 (a :: b :: t) = ham 3 a b :: dists 3 (b :: t) := by
  simp [dists]

theorem key3 : ∀ a < 8, ∀ b < 8, ∀ c < 8, ham 3 a b = 3 → ham 3 b c = 3 → a = c := by
  decide

theorem key2 : ∀ a < 8, ∀ b < 8, ham 3 a b = 2 → ham 3 0 a % 2 = ham 3 0 b % 2 := by
  decide

/-- Distance-3 steps are antipodal, so two of them in a row would revisit a vertex. -/
theorem count3 : ∀ (n : ℕ) (l : List ℕ), l.length ≤ n → l.Nodup → (∀ x ∈ l, x < 8) →
    (dists 3 l).count 3 ≤ l.length / 2 := by
  intro n
  induction n with
  | zero =>
    intro l hl _ _
    rw [List.length_eq_zero_iff.1 (by omega : l.length = 0)]; simp [dists]
  | succ n ih =>
    intro l hl hnd hlt
    match l with
    | [] => simp [dists]
    | [a] => simp [dists]
    | [a, b] =>
      rw [dists_cons2]
      have := List.count_le_length (a := 3) (l := [ham 3 a b])
      simp [dists] at this ⊢
      omega
    | a :: b :: c :: t =>
      rw [dists_cons2, dists_cons2]
      have ha := hlt a (by simp); have hb := hlt b (by simp); have hc := hlt c (by simp)
      have hac : a ≠ c := by
        intro h; subst h; simp at hnd
      have ihc := ih (c :: t) (by simp at hl ⊢; omega) (by simp at hnd ⊢; tauto)
        (fun x hx => hlt x (by simp at hx ⊢; tauto))
      have ihb := ih (b :: c :: t) (by simp at hl ⊢; omega) (List.nodup_cons.1 hnd).2
        (fun x hx => hlt x (by simp at hx ⊢; tauto))
      rw [dists_cons2] at ihb
      by_cases h1 : ham 3 a b = 3
      · have h2 : ham 3 b c ≠ 3 := fun h2 => hac (key3 a ha b hb c hc h1 h2)
        rw [h1, List.count_cons_self, List.count_cons_of_ne h2]
        simp only [List.length_cons] at ihc ⊢
        omega
      · rw [List.count_cons_of_ne h1]
        simp only [List.length_cons] at ihb ⊢
        omega

/-- With only distance-2 steps the parity of the bit count never changes. -/
theorem par2 : ∀ (l : List ℕ) (a : ℕ), (∀ x ∈ a :: l, x < 8) → (∀ d ∈ dists 3 (a :: l), d = 2) →
    ∀ x ∈ a :: l, ham 3 0 x % 2 = ham 3 0 a % 2 := by
  intro l
  induction l with
  | nil => intro a _ _ x hx; simp at hx; rw [hx]
  | cons b t ih =>
    intro a hlt hd x hx
    rw [dists_cons2] at hd
    have hab : ham 3 0 a % 2 = ham 3 0 b % 2 :=
      key2 a (hlt a (by simp)) b (hlt b (by simp)) (hd _ (by simp))
    have ih' := ih b (fun y hy => hlt y (by simp at hy ⊢; tauto))
      (fun d hd' => hd d (by simp [hd']))
    rcases List.mem_cons.1 hx with rfl | hx
    · rfl
    · rw [ih' x hx, hab]

end OMA.P_mo_430023

open OMA.S_mo_430023 OMA.P_mo_430023 in
theorem OMA.solution : type_of% @OMA.S_mo_430023.main := by
  refine ⟨⟨[0, 1, 3, 2, 6, 7, 5, 4], List.mem_permutations'.2 (by decide), by decide⟩, ?_,
    ⟨[0, 7, 3, 4, 5, 2, 6, 1], List.mem_permutations'.2 (by decide), by decide⟩, ?_⟩
  · rintro ⟨l, hl, hd⟩
    have hp := List.mem_permutations'.1 hl
    have hlt : ∀ x ∈ l, x < 8 := fun x hx => List.mem_range.1 (hp.subset hx)
    have h0 : 0 ∈ l := hp.symm.subset (List.mem_range.2 (by norm_num))
    have h1 : 1 ∈ l := hp.symm.subset (List.mem_range.2 (by norm_num))
    match l, hlt, hd, h0, h1 with
    | a :: t, hlt, hd, h0, h1 =>
      have hall : ∀ d ∈ dists 3 (a :: t), d = 2 := by
        intro d hdm
        have := hd.subset hdm
        simpa using this
      have e0 := par2 t a hlt hall 0 h0
      have e1 := par2 t a hlt hall 1 h1
      have : ham 3 0 0 % 2 ≠ ham 3 0 1 % 2 := by decide
      exact this (e0.trans e1.symm)
  · rintro ⟨l, hl, hd⟩
    have hp := List.mem_permutations'.1 hl
    have hlt : ∀ x ∈ l, x < 8 := fun x hx => List.mem_range.1 (hp.subset hx)
    have hlen : l.length = 8 := by rw [hp.length_eq]; simp
    have hnd : l.Nodup := hp.nodup_iff.2 (List.nodup_range)
    have hc := count3 l.length l le_rfl hnd hlt
    rw [hd.count_eq, hlen] at hc
    simp at hc
