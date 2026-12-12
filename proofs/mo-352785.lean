import OMAStatements.S_mo_352785
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# A finite formula for strict distance rankings on a line

Source: https://mathoverflow.net/questions/352785
Credit: @MacChan1203

We prove the strict homogeneous version of Fourier–Motzkin elimination.
In particular, no bound on the sizes of real coordinates is needed.
-/

open OMA.S_mo_352785

namespace DistanceOrders

variable {n : ℕ}

noncomputable def ev (a : Row n) (x : Fin n → ℝ) : ℝ :=
  ∑ i, (a i : ℝ) * x i

def Feasible (s : Finset (Row n)) : Prop :=
  ∃ x : Fin n → ℝ, ∀ a ∈ s, 0 < ev a x

lemma ev_sub (a b : Row n) (x : Fin n → ℝ) :
    ev (a - b) x = ev a x - ev b x := by
  simp [ev, sub_mul, Finset.sum_sub_distrib]

lemma ev_combine (k : Fin n) (a b : Row n) (x : Fin n → ℝ) :
    ev (combine k a b) x = (a k : ℝ) * ev b x - (b k : ℝ) * ev a x := by
  simp [ev, combine, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]

lemma ev_shift (k : Fin n) (a : Row n) (x : Fin n → ℝ) (t : ℝ) :
    ev a (fun i => x i + if i = k then t else 0) = ev a x + (a k : ℝ) * t := by
  simp [ev, mul_add, Finset.sum_add_distrib, mul_ite]

lemma ev_col (j : Fin n) (x : Fin n → ℝ) : ev (col j) x = x j := by
  simp [ev, col, ite_mul]

lemma ev_vec (o : Edge n → Bool) (e : Edge n) (x : Fin n → ℝ) :
    ev (vec o e) x = if o e then delta x e else -delta x e := by
  cases h : o e <;> simp [vec, h, ev_sub, ev_col, delta]

/-- Strict lower and upper bounds, including empty or one-sided systems. -/
lemma separator {ι : Type} (l u : Finset ι) (f : ι → ℝ)
    (h : ∀ a ∈ l, ∀ b ∈ u, f a < f b) :
    ∃ t : ℝ, (∀ a ∈ l, f a < t) ∧ (∀ b ∈ u, t < f b) := by
  by_cases hl : l.Nonempty
  · obtain ⟨a, ha, hmax⟩ := l.exists_max_image f hl
    by_cases hu : u.Nonempty
    · obtain ⟨b, hb, hmin⟩ := u.exists_min_image f hu
      obtain ⟨t, ht, ht'⟩ := exists_between (h a ha b hb)
      exact ⟨t, fun i hi => (hmax i hi).trans_lt ht, fun i hi => ht'.trans_le (hmin i hi)⟩
    · obtain ⟨t, ht⟩ := exists_gt (f a)
      exact ⟨t, fun i hi => (hmax i hi).trans_lt ht, fun i hi => (hu ⟨i, hi⟩).elim⟩
  · by_cases hu : u.Nonempty
    · obtain ⟨b, hb, hmin⟩ := u.exists_min_image f hu
      obtain ⟨t, ht⟩ := exists_lt (f b)
      exact ⟨t, fun i hi => (hl ⟨i, hi⟩).elim, fun i hi => ht.trans_le (hmin i hi)⟩
    · exact ⟨0, fun i hi => (hl ⟨i, hi⟩).elim, fun i hi => (hu ⟨i, hi⟩).elim⟩

/-- A projected solution lifts by a shift in the eliminated coordinate.
The paired rows say exactly that every lower bound is below every upper bound. -/
lemma project_iff (k : Fin n) (s : Finset (Row n)) :
    Feasible s ↔ Feasible (project k s) := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, fun c hc => ?_⟩
    rcases Finset.mem_union.mp hc with hz | hp
    · exact hx c (Finset.mem_filter.mp hz).1
    · obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
      obtain ⟨ha, hpos⟩ := Finset.mem_filter.mp ha
      obtain ⟨hb, hneg⟩ := Finset.mem_filter.mp hb
      rw [ev_combine]
      exact sub_pos.mpr ((mul_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hneg) (hx a ha)).trans
        (mul_pos (Int.cast_pos.mpr hpos) (hx b hb)))
  · rintro ⟨x, hx⟩
    let l := s.filter fun a => 0 < a k
    let u := s.filter fun b => b k < 0
    let f (a : Row n) := -ev a x / (a k : ℝ)
    have gap : ∀ a ∈ l, ∀ b ∈ u, f a < f b := by
      intro a ha b hb
      have hpos : (0 : ℝ) < a k := Int.cast_pos.mpr (Finset.mem_filter.mp ha).2
      have hneg : (b k : ℝ) < 0 := Int.cast_lt_zero.mpr (Finset.mem_filter.mp hb).2
      have h := hx (combine k a b) (Finset.mem_union.mpr (Or.inr
        (Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩)))
      rw [ev_combine] at h
      dsimp [f]
      rw [div_lt_iff₀ hpos, div_mul_eq_mul_div, lt_div_iff_of_neg hneg]
      linarith only [h]
    obtain ⟨t, ht, ht'⟩ := separator l u f gap
    refine ⟨fun i => x i + if i = k then t else 0, fun a ha => ?_⟩
    rw [ev_shift]
    rcases lt_trichotomy (a k) 0 with h | h | h
    · have hneg : (a k : ℝ) < 0 := Int.cast_lt_zero.mpr h
      have hb := (lt_div_iff_of_neg' hneg).mp (ht' a (Finset.mem_filter.mpr ⟨ha, h⟩))
      simpa only [add_comm] using neg_lt_iff_pos_add.mp hb
    · have hz := hx a (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨ha, h⟩)))
      simpa [h] using hz
    · have hpos : (0 : ℝ) < a k := Int.cast_pos.mpr h
      have hb := (div_lt_iff₀' hpos).mp (ht a (Finset.mem_filter.mpr ⟨ha, h⟩))
      simpa only [add_comm] using neg_lt_iff_pos_add.mp hb

lemma elim_iff (ks : List (Fin n)) (s : Finset (Row n)) :
    Feasible s ↔ Feasible (elim ks s) := by
  induction ks generalizing s with
  | nil => exact Iff.rfl
  | cons k ks ih => exact (project_iff k s).trans (ih (project k s))

/-- A column becomes zero at its elimination step and remains zero. -/
lemma zero_column (ks : List (Fin n)) (s : Finset (Row n)) (i : Fin n)
    (h : i ∈ ks ∨ ∀ a ∈ s, a i = 0) :
    ∀ a ∈ elim ks s, a i = 0 := by
  induction ks generalizing s with
  | nil => exact h.resolve_left (by simp)
  | cons k ks ih =>
    apply ih
    by_cases hi : i ∈ ks
    · exact Or.inl hi
    have h' : i = k ∨ ∀ a ∈ s, a i = 0 := by simpa [hi] using h
    right
    intro c hc
    rcases Finset.mem_union.mp hc with hz | hp
    · obtain ⟨hc, hck⟩ := Finset.mem_filter.mp hz
      rcases h' with rfl | hs
      · exact hck
      · exact hs c hc
    · obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
      rcases h' with rfl | hs
      · simp [combine, mul_comm]
      · simp [combine, hs a (Finset.mem_filter.mp ha).1, hs b (Finset.mem_filter.mp hb).1]

lemma empty_iff (s : Finset (Row n)) :
    Feasible s ↔ elim (List.finRange n) s = ∅ := by
  rw [elim_iff (List.finRange n)]
  constructor
  · rintro ⟨x, hx⟩
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    have hz : ∀ i, a i = 0 := fun i =>
      zero_column _ s i (Or.inl (List.mem_finRange i)) a ha
    have h := hx a ha
    simp [ev, hz] at h
  · intro h
    exact ⟨fun _ => 0, by simp [h]⟩

/-- Checking the first rank and consecutive ranks suffices. This includes the
empty ranking, for which no first edge has to be chosen. -/
lemma consecutive {α : Type} {m : ℕ} (r : α ≃ Fin m) (g : α → ℝ)
    (hz : ∀ a, (r a).val = 0 → 0 < g a)
    (hs : ∀ a b, (r a).val + 1 = (r b).val → g a < g b) :
    (∀ a, 0 < g a) ∧ ∀ a b, r a < r b → g a < g b := by
  have aux : ∀ j : ℕ, ∀ b, (r b).val = j →
      0 < g b ∧ ∀ a, r a < r b → g a < g b := by
    intro j
    induction j with
    | zero =>
      intro b hb
      exact ⟨hz b hb, fun a ha => by omega⟩
    | succ j ih =>
      intro b hb
      let c := r.symm ⟨j, by omega⟩
      have hc : (r c).val = j := by simp [c]
      obtain ⟨hp, hlt⟩ := ih c hc
      have hcb := hs c b (by omega)
      refine ⟨hp.trans hcb, ?_⟩
      intro a ha
      by_cases heq : r a = r c
      · exact r.injective heq ▸ hcb
      · exact (hlt a (by omega)).trans hcb
  exact ⟨fun a => (aux _ a rfl).1, fun a b => (aux _ b rfl).2 a⟩

/-- The rows encode positivity of the signed lengths and their strict comparisons. -/
lemma rows_iff (r : Ranking n) (o : Edge n → Bool) :
    Feasible (rows r o) ↔ ∃ x : Fin n → ℝ,
      (∀ e, 0 < ev (vec o e) x) ∧
      ∀ e f, r e < r f → ev (vec o e) x < ev (vec o f) x := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, consecutive r (fun e => ev (vec o e) x) ?_ ?_⟩
    · intro e he
      exact hx _ (Finset.mem_union.mpr (Or.inl
        (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩)))
    intro e f hef
    have h := hx (vec o f - vec o e) (Finset.mem_union.mpr (Or.inr
      (Finset.mem_image.mpr ⟨(e, f), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hef⟩, rfl⟩)))
    rwa [ev_sub, sub_pos] at h
  · rintro ⟨x, hp, hlt⟩
    refine ⟨x, fun a ha => ?_⟩
    rcases Finset.mem_union.mp ha with he | hef
    · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp he
      exact hp e
    · obtain ⟨⟨e, f⟩, he, rfl⟩ := Finset.mem_image.mp hef
      rw [ev_sub]
      have hstep : (r e).val + 1 = (r f).val := (Finset.mem_filter.mp he).2
      exact sub_pos.mpr (hlt e f (by omega))

/-- Choosing a sign makes each positive signed length equal to the absolute distance. -/
lemma realizes_iff (ordered : Bool) (r : Ranking n) :
    Realizes ordered r ↔ ∃ o : Edge n → Bool,
      (∀ e, ordered = true → o e = true) ∧ elim (List.finRange n) (rows r o) = ∅ := by
  constructor
  · rintro ⟨x, hx, hlt⟩
    let o := fun e : Edge n => decide (0 < delta x e)
    have he : ∀ e, ev (vec o e) x = |delta x e| := by
      intro e
      by_cases h : 0 < delta x e
      · simp [ev_vec, o, h, abs_of_pos h]
      · simp [ev_vec, o, h, abs_of_nonpos (le_of_not_gt h)]
    refine ⟨o, fun e h => decide_eq_true ((hx e).2 h), (empty_iff _).mp
      ((rows_iff r o).mpr ⟨x, ?_, ?_⟩)⟩
    · intro e
      rw [he]
      exact abs_pos.mpr (hx e).1
    · intro e f hef
      rw [he, he]
      exact hlt e f hef
  · rintro ⟨o, ho, hs⟩
    obtain ⟨x, hp, hlt⟩ := (rows_iff r o).mp ((empty_iff _).mpr hs)
    have he : ∀ e, |delta x e| = ev (vec o e) x := by
      intro e
      have h := hp e
      cases heo : o e
      · simp [ev_vec, heo] at h ⊢
        exact h.le
      · simp [ev_vec, heo] at h ⊢
        exact h.le
    refine ⟨x, fun e => ⟨abs_pos.mp (by rw [he]; exact hp e), ?_⟩, ?_⟩
    · intro h
      simpa [ev_vec, ho e h] using hp e
    · intro e f hef
      rw [he, he]
      exact hlt e f hef

end DistanceOrders

theorem OMA.solution : type_of% @OMA.S_mo_352785.main := by
  intro n ordered
  unfold count answer
  apply congrArg Finset.card
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact DistanceOrders.realizes_iff ordered r
