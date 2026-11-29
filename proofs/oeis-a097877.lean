import OMAStatements.S_oeis_a097877
import Mathlib

open OMA.S_oeis_a097877

/-- Balance of a word: ups minus downs. -/
def OMA.a097877_bal (w : List Bool) : ℤ := (w.count true : ℤ) - w.count false

theorem OMA.a097877_bal_append (u v : List Bool) :
    OMA.a097877_bal (u ++ v) = OMA.a097877_bal u + OMA.a097877_bal v := by
  simp only [OMA.a097877_bal, List.count_append]
  push_cast
  ring

theorem OMA.a097877_bal_st : OMA.a097877_bal [true] = 1 := by
  simp [OMA.a097877_bal]

theorem OMA.a097877_bal_sf : OMA.a097877_bal [false] = -1 := by
  simp [OMA.a097877_bal]

theorem OMA.a097877_bal_true (u : List Bool) :
    OMA.a097877_bal (true :: u) = OMA.a097877_bal u + 1 := by
  have h := OMA.a097877_bal_append [true] u
  rw [OMA.a097877_bal_st] at h
  rw [show true :: u = [true] ++ u from rfl, h]
  ring

theorem OMA.a097877_lp {α : Type} (u : List α) (h : u ≠ []) : 0 < u.length := by
  cases u with
  | nil => exact absurd rfl h
  | cons x xs => simp

/-- Dyck words, in terms of balances of prefixes. -/
def OMA.a097877_D (w : List Bool) : Prop :=
  OMA.a097877_bal w = 0 ∧ ∀ u v, w = u ++ v → 0 ≤ OMA.a097877_bal u

/-- Primitive Dyck words, in terms of balances of prefixes. -/
def OMA.a097877_P (e : List Bool) : Prop :=
  e ≠ [] ∧ OMA.a097877_D e ∧ ∀ u v, e = u ++ v → u ≠ [] → v ≠ [] → 0 < OMA.a097877_bal u

theorem OMA.a097877_D_iff (w : List Bool) : IsDyck w ↔ OMA.a097877_D w := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by unfold OMA.a097877_bal; omega, ?_⟩
    rintro u v rfl
    have h3 := h2 u.length (by simp)
    have e : (u ++ v).take u.length = u := by simp
    rw [e] at h3
    unfold OMA.a097877_bal
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨by unfold OMA.a097877_bal at h1; omega, fun j _ => ?_⟩
    have h3 := h2 (w.take j) (w.drop j) (List.take_append_drop j w).symm
    unfold OMA.a097877_bal at h3
    omega

theorem OMA.a097877_P_iff (e : List Bool) : IsPrimitive e ↔ OMA.a097877_P e := by
  constructor
  · rintro ⟨h0, hd, h⟩
    have hD := (OMA.a097877_D_iff e).1 hd
    refine ⟨h0, hD, ?_⟩
    rintro u v rfl hu hv
    have h1 := hD.2 u v rfl
    rcases lt_or_eq_of_le h1 with h1 | h1
    · exact h1
    · exfalso
      have hlu := OMA.a097877_lp u hu
      have hlv := OMA.a097877_lp v hv
      apply h u.length hlu (by rw [List.length_append]; omega)
      have e1 : (u ++ v).take u.length = u := by simp
      rw [e1, OMA.a097877_D_iff]
      exact ⟨h1.symm, fun x y hxy => hD.2 x (y ++ v) (by rw [hxy, List.append_assoc])⟩
  · rintro ⟨h0, hD, h⟩
    refine ⟨h0, (OMA.a097877_D_iff e).2 hD, fun j hj1 hj2 hdy => ?_⟩
    have h1 := h (e.take j) (e.drop j) (List.take_append_drop j e).symm
      (fun hh => by
        have h4 := congrArg List.length hh
        rw [List.length_take] at h4
        simp only [List.length_nil] at h4
        omega)
      (fun hh => by
        have h4 := congrArg List.length hh
        rw [List.length_drop] at h4
        simp only [List.length_nil] at h4
        omega)
    have h2 := ((OMA.a097877_D_iff _).1 hdy).1
    omega

theorem OMA.a097877_D_nil : OMA.a097877_D [] := by
  refine ⟨by simp [OMA.a097877_bal], fun u v h => ?_⟩
  cases u with
  | nil => simp [OMA.a097877_bal]
  | cons x xs => simp at h

theorem OMA.a097877_D_append {u v : List Bool} (hu : OMA.a097877_D u) (hv : OMA.a097877_D v) :
    OMA.a097877_D (u ++ v) := by
  refine ⟨by rw [OMA.a097877_bal_append, hu.1, hv.1]; rfl, fun x y h => ?_⟩
  rcases List.append_eq_append_iff.1 h with ⟨c, h1, h2⟩ | ⟨c, h1, h2⟩
  · rw [h1, OMA.a097877_bal_append, hu.1]
    have := hv.2 c y h2
    omega
  · exact hu.2 x c h1

theorem OMA.a097877_D_cancel {u v : List Bool} (hu : OMA.a097877_D u)
    (huv : OMA.a097877_D (u ++ v)) : OMA.a097877_D v := by
  refine ⟨by have := huv.1; rw [OMA.a097877_bal_append, hu.1] at this; omega, fun x y h => ?_⟩
  have := huv.2 (u ++ x) y (by rw [h, List.append_assoc])
  rw [OMA.a097877_bal_append, hu.1] at this
  omega

/-- Prefixes of `true :: y ++ [false]`. -/
theorem OMA.a097877_pre {y u v : List Bool} (h : true :: (y ++ [false]) = u ++ v) (hv : v ≠ []) :
    u = [] ∨ ∃ u' c, u = true :: u' ∧ y = u' ++ c := by
  cases u with
  | nil => exact Or.inl rfl
  | cons x u' =>
    right
    have h1 := List.cons.inj h
    obtain ⟨rfl, h2⟩ := h1
    rcases List.append_eq_append_iff.1 h2 with ⟨c, h3, h4⟩ | ⟨c, h3, h4⟩
    · cases c with
      | nil => exact ⟨u', [], rfl, by rw [h3, List.append_nil, List.append_nil]⟩
      | cons z c =>
        exfalso
        have h5 := (List.cons.inj h4).2
        cases c with
        | nil => exact hv h5.symm
        | cons z2 c2 => simp at h5
    · exact ⟨u', c, rfl, h3⟩

theorem OMA.a097877_P_of_D {y : List Bool} (hy : OMA.a097877_D y) :
    OMA.a097877_P (true :: (y ++ [false])) := by
  have hb : OMA.a097877_bal (true :: (y ++ [false])) = 0 := by
    rw [OMA.a097877_bal_true, OMA.a097877_bal_append, hy.1, OMA.a097877_bal_sf]
    rfl
  refine ⟨by simp, ⟨hb, fun u v h => ?_⟩, fun u v h hu hv => ?_⟩
  · by_cases hv : v = []
    · subst hv
      rw [List.append_nil] at h
      rw [← h, hb]
    · rcases OMA.a097877_pre h hv with rfl | ⟨u', c, rfl, hc⟩
      · simp [OMA.a097877_bal]
      · have := hy.2 u' c hc
        rw [OMA.a097877_bal_true]
        omega
  · rcases OMA.a097877_pre h hv with rfl | ⟨u', c, rfl, hc⟩
    · exact absurd rfl hu
    · have := hy.2 u' c hc
      rw [OMA.a097877_bal_true]
      omega

theorem OMA.a097877_P_shape {c : List Bool} (hc : OMA.a097877_P c) :
    ∃ y, OMA.a097877_D y ∧ c = true :: (y ++ [false]) := by
  obtain ⟨h0, hD, hP⟩ := hc
  cases c with
  | nil => exact absurd rfl h0
  | cons x t =>
    have ht : t ≠ [] := by
      rintro rfl
      have h1 := hD.1
      cases x
      · rw [OMA.a097877_bal_sf] at h1; omega
      · rw [OMA.a097877_bal_st] at h1; omega
    have hx : x = true := by
      have h1 := hP [x] t rfl (by simp) ht
      cases x
      · rw [OMA.a097877_bal_sf] at h1; omega
      · rfl
    subst hx
    obtain ⟨y, l, rfl⟩ : ∃ y l, t = y ++ [l] :=
      ⟨t.dropLast, t.getLast ht, (List.dropLast_append_getLast ht).symm⟩
    have h1 := hP (true :: y) [l] rfl (by simp) (by simp)
    have h2 := hD.1
    rw [OMA.a097877_bal_true, OMA.a097877_bal_append] at h2
    rw [OMA.a097877_bal_true] at h1
    have hl : l = false := by
      cases l
      · rfl
      · rw [OMA.a097877_bal_st] at h2; omega
    subst hl
    rw [OMA.a097877_bal_sf] at h2
    refine ⟨y, ⟨by omega, fun x' z hz => ?_⟩, rfl⟩
    have h3 := hP (true :: x') (z ++ [false]) (by rw [hz]; simp) (by simp) (by simp)
    rw [OMA.a097877_bal_true] at h3
    omega

/-- First-return decomposition. -/
theorem OMA.a097877_first {w : List Bool} (hw : OMA.a097877_D w) (h0 : w ≠ []) :
    ∃ e r, w = e ++ r ∧ OMA.a097877_P e ∧ OMA.a097877_D r := by
  classical
  have hlw := OMA.a097877_lp w h0
  have hex : ∃ j, 0 < j ∧ OMA.a097877_bal (w.take j) = 0 :=
    ⟨w.length, hlw, by rw [List.take_length]; exact hw.1⟩
  have hj := Nat.find_spec hex
  have hjle : Nat.find hex ≤ w.length :=
    Nat.find_min' hex ⟨hlw, by rw [List.take_length]; exact hw.1⟩
  have hsplit : ∀ u v : List Bool, w.take (Nat.find hex) = u ++ v →
      w = u ++ (v ++ w.drop (Nat.find hex)) := by
    intro u v h
    rw [← List.append_assoc, ← h, List.take_append_drop]
  have hDe : OMA.a097877_D (w.take (Nat.find hex)) :=
    ⟨hj.2, fun u v h => hw.2 u _ (hsplit u v h)⟩
  refine ⟨w.take (Nat.find hex), w.drop (Nat.find hex), (List.take_append_drop _ _).symm, ?_, ?_⟩
  · refine ⟨?_, hDe, ?_⟩
    · intro hh
      have h4 := congrArg List.length hh
      rw [List.length_take] at h4
      simp only [List.length_nil] at h4
      omega
    · intro u v h hu hv
      have hlu := OMA.a097877_lp u hu
      have hlv := OMA.a097877_lp v hv
      have hlen : u.length + v.length = Nat.find hex := by
        have h4 := congrArg List.length h
        rw [List.length_take, List.length_append] at h4
        omega
      have hu' : w.take u.length = u := by
        have h5 := hsplit u v h
        have h6 : (u ++ (v ++ w.drop (Nat.find hex))).take u.length = u := by simp
        rw [← h5] at h6
        exact h6
      have h1 := Nat.find_min hex (show u.length < Nat.find hex by omega)
      rw [hu'] at h1
      have h2 := hw.2 u _ (hsplit u v h)
      rcases lt_or_eq_of_le h2 with h3 | h3
      · exact h3
      · exact absurd ⟨hlu, h3.symm⟩ h1
  · exact OMA.a097877_D_cancel hDe (by rw [List.take_append_drop]; exact hw)

/-- Last-component decomposition. -/
theorem OMA.a097877_last : ∀ (n : ℕ) (w : List Bool), w.length ≤ n → OMA.a097877_D w → w ≠ [] →
    ∃ p e, w = p ++ e ∧ OMA.a097877_D p ∧ OMA.a097877_P e := by
  intro n
  induction n with
  | zero =>
    intro w hl _ h0
    have := OMA.a097877_lp w h0
    omega
  | succ n ih =>
    intro w hl hw h0
    obtain ⟨e, r, rfl, he, hr⟩ := OMA.a097877_first hw h0
    by_cases hr0 : r = []
    · subst hr0
      exact ⟨[], e, by simp, OMA.a097877_D_nil, he⟩
    · have hle := OMA.a097877_lp e he.1
      rw [List.length_append] at hl
      obtain ⟨p, e', rfl, hp, he'⟩ := ih r (by omega) hr hr0
      exact ⟨e ++ p, e', by simp, OMA.a097877_D_append he.2.1 hp, he'⟩

theorem OMA.a097877_P_unique {e e' r r' : List Bool} (he : OMA.a097877_P e)
    (he' : OMA.a097877_P e') (h : e ++ r = e' ++ r') : e = e' ∧ r = r' := by
  rcases List.append_eq_append_iff.1 h with ⟨c, h1, h2⟩ | ⟨c, h1, h2⟩
  · by_cases hc : c = []
    · subst hc
      rw [List.append_nil] at h1
      rw [List.nil_append] at h2
      exact ⟨h1.symm, h2⟩
    · have h3 := he'.2.2 e c h1 he.1 hc
      rw [he.2.1.1] at h3
      exact absurd h3 (lt_irrefl 0)
  · by_cases hc : c = []
    · subst hc
      rw [List.append_nil] at h1
      rw [List.nil_append] at h2
      exact ⟨h1, h2.symm⟩
    · have h3 := he.2.2 e' c h1 he'.1 hc
      rw [he'.2.1.1] at h3
      exact absurd h3 (lt_irrefl 0)

theorem OMA.a097877_last_unique {a a' e e' : List Bool} (ha : OMA.a097877_D a)
    (ha' : OMA.a097877_D a') (he : OMA.a097877_P e) (he' : OMA.a097877_P e')
    (h : a ++ e = a' ++ e') : a = a' ∧ e = e' := by
  rcases List.append_eq_append_iff.1 h with ⟨c, h1, h2⟩ | ⟨c, h1, h2⟩
  · by_cases hc : c = []
    · subst hc
      rw [List.append_nil] at h1
      rw [List.nil_append] at h2
      exact ⟨h1.symm, h2⟩
    · have h3 := he.2.2 c e' h2 hc he'.1
      have h4 := (OMA.a097877_D_cancel ha (h1 ▸ ha')).1
      omega
  · by_cases hc : c = []
    · subst hc
      rw [List.append_nil] at h1
      rw [List.nil_append] at h2
      exact ⟨h1, h2.symm⟩
    · have h3 := he'.2.2 c e h2 hc he.1
      have h4 := (OMA.a097877_D_cancel ha' (h1 ▸ ha)).1
      omega

/-- Number of nonempty prefixes on which the height `h + bal` vanishes. -/
def OMA.a097877_zc : ℤ → List Bool → ℕ
  | _, [] => 0
  | h, x :: xs => (if h + OMA.a097877_bal [x] = 0 then 1 else 0) +
      OMA.a097877_zc (h + OMA.a097877_bal [x]) xs

theorem OMA.a097877_zc_append (u v : List Bool) (h : ℤ) :
    OMA.a097877_zc h (u ++ v) =
      OMA.a097877_zc h u + OMA.a097877_zc (h + OMA.a097877_bal u) v := by
  induction u generalizing h with
  | nil => simp [OMA.a097877_zc, OMA.a097877_bal]
  | cons x u ih =>
    have e : OMA.a097877_bal (x :: u) = OMA.a097877_bal [x] + OMA.a097877_bal u :=
      OMA.a097877_bal_append [x] u
    simp only [List.cons_append, OMA.a097877_zc, ih, e, add_assoc]

theorem OMA.a097877_zc_zero : ∀ (w : List Bool) (h : ℤ),
    (∀ u v, w = u ++ v → u ≠ [] → h + OMA.a097877_bal u ≠ 0) → OMA.a097877_zc h w = 0 := by
  intro w
  induction w with
  | nil => intro h _; rfl
  | cons x xs ih =>
    intro h hh
    have h1 := hh [x] xs rfl (by simp)
    simp only [OMA.a097877_zc, if_neg h1, zero_add]
    apply ih
    intro u v huv hu
    have h2 := hh (x :: u) v (by rw [huv]; rfl) (by simp)
    rwa [show OMA.a097877_bal (x :: u) = OMA.a097877_bal [x] + OMA.a097877_bal u from
      OMA.a097877_bal_append [x] u, ← add_assoc] at h2

theorem OMA.a097877_zc_P1 {e : List Bool} (he : OMA.a097877_P e) : OMA.a097877_zc 1 e = 0 :=
  OMA.a097877_zc_zero e 1 (fun u v h _ => by have := he.2.1.2 u v h; omega)

theorem OMA.a097877_zc_P0 {e : List Bool} (he : OMA.a097877_P e) : OMA.a097877_zc 0 e = 1 := by
  obtain ⟨y, hy, rfl⟩ := OMA.a097877_P_shape he
  have h1 : OMA.a097877_zc 1 y = 0 :=
    OMA.a097877_zc_zero y 1 (fun u v h _ => by have := hy.2 u v h; omega)
  have h2 : OMA.a097877_zc 0 (true :: (y ++ [false])) = OMA.a097877_zc 1 (y ++ [false]) := by
    simp [OMA.a097877_zc, OMA.a097877_bal_st]
  rw [h2, OMA.a097877_zc_append, h1, hy.1]
  simp [OMA.a097877_zc, OMA.a097877_bal_sf]

theorem OMA.a097877_rot_rank {p q : List Bool} (h : Rotation p q) :
    OMA.a097877_zc 0 p = OMA.a097877_zc 0 q + 1 := by
  obtain ⟨a, e, b, ha, he, hb, rfl, rfl⟩ := h
  have hA := (OMA.a097877_D_iff _).1 ha
  have hE := (OMA.a097877_P_iff e).1 he
  have ba : OMA.a097877_bal a = 1 := by
    have h1 := hA.1
    rw [OMA.a097877_bal_append, OMA.a097877_bal_sf] at h1
    omega
  have e0 := OMA.a097877_zc_P0 hE
  have e1 := OMA.a097877_zc_P1 hE
  have hf : OMA.a097877_zc 1 [false] = 1 := by
    simp [OMA.a097877_zc, OMA.a097877_bal_sf]
  rw [OMA.a097877_zc_append, OMA.a097877_zc_append, OMA.a097877_zc_append,
    OMA.a097877_zc_append, OMA.a097877_zc_append, OMA.a097877_zc_append]
  simp only [OMA.a097877_bal_append, ba, OMA.a097877_bal_sf, hE.2.1.1]
  norm_num
  rw [e0, e1, hf]
  omega

theorem OMA.a097877_le_rank {p q : List Bool} (h : Relation.ReflTransGen Rotation p q) :
    OMA.a097877_zc 0 q ≤ OMA.a097877_zc 0 p ∧
      (OMA.a097877_zc 0 q = OMA.a097877_zc 0 p → q = p) := by
  induction h with
  | refl => exact ⟨le_refl _, fun _ => rfl⟩
  | tail _ hr ih =>
    have h1 := OMA.a097877_rot_rank hr
    exact ⟨by omega, fun h2 => absurd h2 (by omega)⟩

theorem OMA.a097877_cover_iff (q p : List Bool) : IsCover q p ↔ Rotation q p := by
  constructor
  · rintro ⟨hne, hle, hbt⟩
    rcases Relation.ReflTransGen.cases_tail hle with h | ⟨z, hz, hr⟩
    · exact absurd h.symm hne
    · rcases hbt z hz (Relation.ReflTransGen.single hr) with h | h
      · rw [h] at hr
        exact hr
      · rw [h] at hr
        have h1 := OMA.a097877_rot_rank hr
        omega
  · intro hr
    have h1 := OMA.a097877_rot_rank hr
    refine ⟨fun h => ?_, Relation.ReflTransGen.single hr, fun z hz1 hz2 => ?_⟩
    · rw [h] at h1
      omega
    · have a1 := OMA.a097877_le_rank hz1
      have a2 := OMA.a097877_le_rank hz2
      by_cases hc : OMA.a097877_zc 0 z = OMA.a097877_zc 0 q
      · exact Or.inl (a1.2 hc)
      · exact Or.inr (a2.2 (by omega)).symm

theorem OMA.a097877_starts_of {P c b : List Bool} (hP : OMA.a097877_D P) (hc : OMA.a097877_P c)
    (hl : 2 < c.length) : StartsLargeComponent (P ++ (c ++ b)) P.length := by
  refine ⟨?_, P.length + c.length, by omega, by simp only [List.length_append]; omega, ?_⟩
  · have e : (P ++ (c ++ b)).take P.length = P := by simp
    rw [e]
    exact (OMA.a097877_D_iff P).2 hP
  · have e : ((P ++ (c ++ b)).drop P.length).take (P.length + c.length - P.length) = c := by simp
    rw [e]
    exact (OMA.a097877_P_iff c).2 hc

theorem OMA.a097877_starts_dest {w : List Bool} {i : ℕ} (hw : OMA.a097877_D w)
    (h : StartsLargeComponent w i) :
    ∃ P c b, w = P ++ (c ++ b) ∧ i = P.length ∧ OMA.a097877_D P ∧ OMA.a097877_P c ∧
      2 < c.length ∧ OMA.a097877_D b := by
  obtain ⟨hd, j, hj1, hj2, hp⟩ := h
  have hP := (OMA.a097877_D_iff _).1 hd
  have hc := (OMA.a097877_P_iff _).1 hp
  have e1 : w = w.take i ++ (((w.drop i).take (j - i)) ++ (w.drop i).drop (j - i)) := by
    rw [List.take_append_drop, List.take_append_drop]
  have hrest : OMA.a097877_D (((w.drop i).take (j - i)) ++ (w.drop i).drop (j - i)) :=
    OMA.a097877_D_cancel hP (by rw [← e1]; exact hw)
  refine ⟨w.take i, (w.drop i).take (j - i), (w.drop i).drop (j - i), e1, ?_, hP, hc, ?_,
    OMA.a097877_D_cancel hc.2.1 hrest⟩
  · rw [List.length_take]
    omega
  · rw [List.length_take, List.length_drop]
    omega

theorem OMA.a097877_ncard_rel {α β : Type} (s : Set α) (t : Set β) (R : α → β → Prop)
    (h1 : ∀ a ∈ s, ∃ b ∈ t, R a b) (h2 : ∀ b ∈ t, ∃ a ∈ s, R a b)
    (h3 : ∀ a a' b, R a b → R a' b → a = a') (h4 : ∀ a b b', R a b → R a b' → b = b') :
    s.ncard = t.ncard := by
  classical
  refine Set.ncard_congr (fun a ha => Classical.choose (h1 a ha)) ?_ ?_ ?_
  · intro a ha
    exact (Classical.choose_spec (h1 a ha)).1
  · intro a a' ha ha' h
    have r1 := (Classical.choose_spec (h1 a ha)).2
    have r2 := (Classical.choose_spec (h1 a' ha')).2
    rw [← h] at r2
    exact h3 a a' _ r1 r2
  · intro b hb
    obtain ⟨a, ha, hab⟩ := h2 b hb
    exact ⟨a, ha, h4 a _ _ (Classical.choose_spec (h1 a ha)).2 hab⟩

/-- The relation between a lower cover `q` of `w` and the start `i` of a large component. -/
def OMA.a097877_R (w q : List Bool) (i : ℕ) : Prop :=
  ∃ P a e b : List Bool, OMA.a097877_D P ∧ OMA.a097877_D a ∧ OMA.a097877_P e ∧ OMA.a097877_D b ∧
    i = P.length ∧ w = P ++ (true :: (a ++ e ++ [false]) ++ b) ∧
    q = P ++ (true :: (a ++ [false]) ++ (e ++ b))

theorem OMA.a097877_R1 (w q : List Bool) (hq : Rotation q w) :
    ∃ i ∈ {i : ℕ | StartsLargeComponent w i}, OMA.a097877_R w q i := by
  obtain ⟨a, e, b, ha, he, hb, hq', hw'⟩ := hq
  have hA := (OMA.a097877_D_iff _).1 ha
  have hE := (OMA.a097877_P_iff e).1 he
  have hB := (OMA.a097877_D_iff b).1 hb
  obtain ⟨P, c, hPc, hP, hc⟩ := OMA.a097877_last _ (a ++ [false]) le_rfl hA (by simp)
  obtain ⟨y, hy, rfl⟩ := OMA.a097877_P_shape hc
  have ha' : a = P ++ true :: y := by
    have h1 : a ++ [false] = (P ++ true :: y) ++ [false] := by rw [hPc]; simp
    exact List.append_cancel_right h1
  subst ha'
  have hw2 : w = P ++ (true :: (y ++ e ++ [false]) ++ b) := by rw [hw']; simp
  refine ⟨P.length, ?_, P, y, e, b, hP, hy, hE, hB, rfl, hw2, by rw [hq']; simp⟩
  show StartsLargeComponent w P.length
  rw [hw2]
  refine OMA.a097877_starts_of hP (OMA.a097877_P_of_D (OMA.a097877_D_append hy hE.2.1)) ?_
  have := OMA.a097877_lp e hE.1
  simp only [List.length_cons, List.length_append, List.length_nil]
  omega

theorem OMA.a097877_R2 (w : List Bool) (hW : OMA.a097877_D w) (i : ℕ)
    (hi : StartsLargeComponent w i) :
    ∃ q ∈ {q : List Bool | Rotation q w}, OMA.a097877_R w q i := by
  obtain ⟨P, c, b, hw', hi', hP, hc, hl, hB⟩ := OMA.a097877_starts_dest hW hi
  obtain ⟨x, hx, rfl⟩ := OMA.a097877_P_shape hc
  have hx0 : x ≠ [] := by
    rintro rfl
    simp at hl
  obtain ⟨a, e, rfl, ha, he⟩ := OMA.a097877_last _ x le_rfl hx hx0
  refine ⟨P ++ (true :: (a ++ [false]) ++ (e ++ b)), ?_, P, a, e, b, hP, ha, he, hB, hi', hw', rfl⟩
  show Rotation _ w
  refine ⟨P ++ true :: a, e, b, ?_, (OMA.a097877_P_iff e).2 he, (OMA.a097877_D_iff b).2 hB,
    by simp, by rw [hw']; simp⟩
  rw [OMA.a097877_D_iff]
  have h1 : (P ++ true :: a) ++ [false] = P ++ (true :: (a ++ [false])) := by simp
  rw [h1]
  exact OMA.a097877_D_append hP (OMA.a097877_P_of_D ha).2.1

theorem OMA.a097877_R3 (w : List Bool) (q q' : List Bool) (i : ℕ)
    (h1 : OMA.a097877_R w q i) (h2 : OMA.a097877_R w q' i) : q = q' := by
  obtain ⟨P, a, e, b, hP, ha, he, hb, hi, hw1, rfl⟩ := h1
  obtain ⟨P', a', e', b', hP', ha', he', hb', hi', hw2, rfl⟩ := h2
  obtain ⟨rfl, h⟩ := List.append_inj (hw1.symm.trans hw2) (by omega)
  obtain ⟨h5, rfl⟩ := OMA.a097877_P_unique (OMA.a097877_P_of_D (OMA.a097877_D_append ha he.2.1))
    (OMA.a097877_P_of_D (OMA.a097877_D_append ha' he'.2.1)) h
  have h6 : a ++ e = a' ++ e' := List.append_cancel_right (List.cons.inj h5).2
  obtain ⟨rfl, rfl⟩ := OMA.a097877_last_unique ha ha' he he' h6
  rfl

/-- Two decompositions `P ++ true :: a` of the same word, with `P` and `a` Dyck, have the same `P`. -/
theorem OMA.a097877_cut {P a P' a' : List Bool} (hP : OMA.a097877_D P) (ha : OMA.a097877_D a)
    (hP' : OMA.a097877_D P') (h : P ++ true :: a = P' ++ true :: a') :
    ¬ P.length < P'.length := by
  intro hlt
  rcases List.append_eq_append_iff.1 h with ⟨c, h1, h2⟩ | ⟨c, h1, h2⟩
  · cases c with
    | nil =>
      rw [List.append_nil] at h1
      rw [h1] at hlt
      omega
    | cons x c =>
      have e1 := (List.cons.inj h2).1
      subst e1
      have h3 : a = c ++ true :: a' := (List.cons.inj h2).2
      have h4 : OMA.a097877_D (true :: c) := OMA.a097877_D_cancel hP (h1 ▸ hP')
      have h5 := h4.1
      rw [OMA.a097877_bal_true] at h5
      have h6 := ha.2 c (true :: a') h3
      omega
  · have h3 := congrArg List.length h1
    rw [List.length_append] at h3
    omega

theorem OMA.a097877_R4 (w : List Bool) (q : List Bool) (i i' : ℕ)
    (h1 : OMA.a097877_R w q i) (h2 : OMA.a097877_R w q i') : i = i' := by
  obtain ⟨P, a, e, b, hP, ha, he, hb, rfl, hw1, hq1⟩ := h1
  obtain ⟨P', a', e', b', hP', ha', he', hb', rfl, hw2, hq2⟩ := h2
  obtain ⟨y, hy, rfl⟩ := OMA.a097877_P_shape he
  obtain ⟨y', hy', rfl⟩ := OMA.a097877_P_shape he'
  have hw : (P ++ true :: a) ++ (true :: (y ++ false :: false :: b)) =
      (P' ++ true :: a') ++ (true :: (y' ++ false :: false :: b')) := by
    have h3 := hw1.symm.trans hw2
    simpa using h3
  have hq : (P ++ true :: a) ++ (false :: true :: (y ++ false :: b)) =
      (P' ++ true :: a') ++ (false :: true :: (y' ++ false :: b')) := by
    have h3 := hq1.symm.trans hq2
    simpa using h3
  have hA : P ++ true :: a = P' ++ true :: a' := by
    rcases List.append_eq_append_iff.1 hw with ⟨c, h1, h2⟩ | ⟨c, h1, h2⟩
    · cases c with
      | nil =>
        rw [List.append_nil] at h1
        exact h1.symm
      | cons x c =>
        exfalso
        rw [h1, List.append_assoc (P ++ true :: a) (x :: c)] at hq
        have h3 := List.append_cancel_left hq
        have e1 := (List.cons.inj h2).1
        have e2 := (List.cons.inj h3).1
        rw [← e1] at e2
        exact Bool.noConfusion e2
    · cases c with
      | nil =>
        rw [List.append_nil] at h1
        exact h1
      | cons x c =>
        exfalso
        rw [h1, List.append_assoc (P' ++ true :: a') (x :: c)] at hq
        have h3 := List.append_cancel_left hq
        have e1 := (List.cons.inj h2).1
        have e2 := (List.cons.inj h3).1
        rw [← e1] at e2
        exact Bool.noConfusion e2
  have c1 := OMA.a097877_cut hP ha hP' hA
  have c2 := OMA.a097877_cut hP' ha' hP hA.symm
  omega

theorem OMA.a097877_key (w : List Bool) (hw : IsDyck w) :
    {q : List Bool | IsCover q w}.ncard = {i : ℕ | StartsLargeComponent w i}.ncard := by
  have hW := (OMA.a097877_D_iff w).1 hw
  have hs : {q : List Bool | IsCover q w} = {q : List Bool | Rotation q w} := by
    ext q
    exact OMA.a097877_cover_iff q w
  rw [hs]
  exact OMA.a097877_ncard_rel _ _ (OMA.a097877_R w) (fun q hq => OMA.a097877_R1 w q hq)
    (fun i hi => OMA.a097877_R2 w hW i hi) (fun q q' i => OMA.a097877_R3 w q q' i)
    (fun q i i' => OMA.a097877_R4 w q i i')

theorem OMA.solution : type_of% @OMA.S_oeis_a097877.main := by
  intro n k
  congr 1
  ext w
  constructor
  · rintro ⟨hd, hl, hk⟩
    exact ⟨hd, hl, by rw [← OMA.a097877_key w hd]; exact hk⟩
  · rintro ⟨hd, hl, hk⟩
    exact ⟨hd, hl, by rw [OMA.a097877_key w hd]; exact hk⟩
