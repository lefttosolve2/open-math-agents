import OMAReductions.R_Erdos342_erdos_342_parts_ii_R1

namespace OMAErdos342H1

open Filter Erdos342

theorem congr_us (a b : ℕ → ℕ) (n m : ℕ) (hab : ∀ i < n, a i = b i) :
    UniqueUlamSum a n m ↔ UniqueUlamSum b n m := by
  have h : ∀ q : ℕ × ℕ, (q.1 < q.2 ∧ q.2 < n ∧ m = a q.1 + a q.2) ↔
      (q.1 < q.2 ∧ q.2 < n ∧ m = b q.1 + b q.2) := by
    intro q
    constructor
    · grind
    · grind
  unfold UniqueUlamSum
  exact existsUnique_congr h

theorem uniq (a b : ℕ → ℕ) (ha : IsUlamSequence a) (hb : IsUlamSequence b) :
    ∀ n, a n = b n := by
  obtain ⟨ha0, ha1, ha⟩ := ha
  obtain ⟨hb0, hb1, hb⟩ := hb
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · grind
    · obtain ⟨hai, hau, ham⟩ := ha n h
      obtain ⟨hbi, hbu, hbm⟩ := hb n h
      have hc := fun m => congr_us a b n m ih
      rcases lt_trichotomy (a n) (b n) with hl | he | hl
      · grind
      · exact he
      · grind

theorem main_H1 : OMA.R_Erdos342_erdos_342_parts_ii_R1.H1 := by
  unfold OMA.R_Erdos342_erdos_342_parts_ii_R1.H1
  rintro ⟨b, hb, p, M, D, hp, hD, hq⟩ a ha
  have hab : a = b := funext (uniq a b ha hb)
  subst hab
  intro d
  refine ⟨p, hp, ?_⟩
  filter_upwards [eventually_ge_atTop M] with m hm
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  have e1 : a (M + r + p) = a (M + r) + D := by
    have := hq 1 r
    grind
  have e2 : a (M + r + p + 1) = a (M + r + 1) + D := by
    have := hq 1 (r + 1)
    grind
  grind

end OMAErdos342H1

theorem OMA.solution : OMA.R_Erdos342_erdos_342_parts_ii_R1.H1 := OMAErdos342H1.main_H1
