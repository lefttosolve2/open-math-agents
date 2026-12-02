import OMAStatements.S_arxiv_2411_16307
import Mathlib

namespace Ax241116307

open OMA.S_arxiv_2411_16307

def triB (T : List (Fin 19 × Fin 19 × Fin 19)) (a b c : Fin 19) : Bool :=
  T.contains (a, b, c) || T.contains (a, c, b) || T.contains (b, a, c) || T.contains (b, c, a)
    || T.contains (c, a, b) || T.contains (c, b, a)

theorem triB_iff (T : List (Fin 19 × Fin 19 × Fin 19)) (a b c : Fin 19) :
    triB T a b c = true ↔ IsTriple T a b c := by
  unfold triB IsTriple
  simp [or_assoc]

def thirdOf (t : Fin 19 × Fin 19 × Fin 19) (a b : Fin 19) : Option (Fin 19) :=
  if t.1 = a ∧ t.2.1 = b then some t.2.2
  else if t.1 = a ∧ t.2.2 = b then some t.2.1
  else if t.2.1 = a ∧ t.1 = b then some t.2.2
  else if t.2.1 = a ∧ t.2.2 = b then some t.1
  else if t.2.2 = a ∧ t.1 = b then some t.2.1
  else if t.2.2 = a ∧ t.2.1 = b then some t.1
  else none

def third (T : List (Fin 19 × Fin 19 × Fin 19)) (a b : Fin 19) : Fin 19 :=
  (T.findSome? (fun t => thirdOf t a b)).getD 0

def chk1 (T : List (Fin 19 × Fin 19 × Fin 19)) : Bool :=
  (List.finRange 19).all fun a => (List.finRange 19).all fun b =>
    a == b || triB T a b (third T a b)

def chk2 (T : List (Fin 19 × Fin 19 × Fin 19)) : Bool :=
  T.all fun t => t.1 != t.2.1 && t.1 != t.2.2 && t.2.1 != t.2.2 && third T t.1 t.2.1 == t.2.2
    && third T t.1 t.2.2 == t.2.1 && third T t.2.1 t.1 == t.2.2 && third T t.2.1 t.2.2 == t.1
    && third T t.2.2 t.1 == t.2.1 && third T t.2.2 t.2.1 == t.1

def chk3 (T : List (Fin 19 × Fin 19 × Fin 19)) : Bool :=
  (List.finRange 19).all fun a => (List.finRange 19).all fun t =>
    a == 0 || t == a || third T t a == 0
      || (t != third T 0 a && third T t (third T 0 a) == third T 0 (third T t a))

def chk4 (T : List (Fin 19 × Fin 19 × Fin 19))
    (w : Fin 19 → Fin 19 × Fin 19 × Fin 19 × Fin 19 × Fin 19) : Bool :=
  (List.finRange 19).all fun x =>
    x == 0 || (triB T x (w x).1 (w x).2.1 && triB T x (w x).2.2.1 (w x).2.2.2.1
      && triB T (w x).2.2.2.2 (w x).1 (w x).2.2.1
      && triB T (w x).2.2.2.2 (w x).2.1 (w x).2.2.2.1 == false)

theorem F1_of (T : List (Fin 19 × Fin 19 × Fin 19)) (h : chk1 T = true) (a b : Fin 19)
    (hab : a ≠ b) : IsTriple T a b (third T a b) := by
  unfold chk1 at h
  rw [List.all_eq_true] at h
  have h1 := h a (List.mem_finRange a)
  rw [List.all_eq_true] at h1
  have h2 := h1 b (List.mem_finRange b)
  rw [Bool.or_eq_true, beq_iff_eq] at h2
  rcases h2 with h2 | h2
  · exact absurd h2 hab
  · exact (triB_iff T a b _).mp h2

theorem F2_of (T : List (Fin 19 × Fin 19 × Fin 19)) (h : chk2 T = true) :
    ∀ t ∈ T, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ third T t.1 t.2.1 = t.2.2 ∧
      third T t.1 t.2.2 = t.2.1 ∧ third T t.2.1 t.1 = t.2.2 ∧ third T t.2.1 t.2.2 = t.1 ∧
      third T t.2.2 t.1 = t.2.1 ∧ third T t.2.2 t.2.1 = t.1 := by
  unfold chk2 at h
  rw [List.all_eq_true] at h
  intro t ht
  have h1 := h t ht
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h1
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨d1, d2⟩, d3⟩, e1⟩, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩ := h1
  exact ⟨d1, d2, d3, e1, e2, e3, e4, e5, e6⟩

theorem V0_of (T : List (Fin 19 × Fin 19 × Fin 19)) (h : chk3 T = true) :
    ∀ a t : Fin 19, (0 : Fin 19) ≠ a → t ≠ a → (0 : Fin 19) ≠ third T t a →
      t ≠ third T 0 a ∧ third T t (third T 0 a) = third T 0 (third T t a) := by
  unfold chk3 at h
  rw [List.all_eq_true] at h
  intro a t ha hta hc
  have h1 := h a (List.mem_finRange a)
  rw [List.all_eq_true] at h1
  have h2 := h1 t (List.mem_finRange t)
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h2
  rcases h2 with ((h2 | h2) | h2) | h2
  · exact absurd h2.symm ha
  · exact absurd h2 hta
  · exact absurd h2.symm hc
  · exact h2

theorem W_of (T : List (Fin 19 × Fin 19 × Fin 19))
    (w : Fin 19 → Fin 19 × Fin 19 × Fin 19 × Fin 19 × Fin 19) (h : chk4 T w = true) :
    ∀ x : Fin 19, x ≠ 0 → IsTriple T x (w x).1 (w x).2.1 ∧ IsTriple T x (w x).2.2.1 (w x).2.2.2.1 ∧
      IsTriple T (w x).2.2.2.2 (w x).1 (w x).2.2.1 ∧
      ¬ IsTriple T (w x).2.2.2.2 (w x).2.1 (w x).2.2.2.1 := by
  unfold chk4 at h
  rw [List.all_eq_true] at h
  intro x hx
  have h1 := h x (List.mem_finRange x)
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
  rcases h1 with h1 | ⟨⟨⟨t1, t2⟩, t3⟩, t4⟩
  · exact absurd h1 hx
  · refine ⟨(triB_iff T _ _ _).mp t1, (triB_iff T _ _ _).mp t2, (triB_iff T _ _ _).mp t3,
      fun hh => ?_⟩
    have h5 := (triB_iff T _ _ _).mpr hh
    rw [t4] at h5
    exact Bool.false_ne_true h5

theorem tri_iff (T : List (Fin 19 × Fin 19 × Fin 19))
    (F1 : ∀ a b : Fin 19, a ≠ b → IsTriple T a b (third T a b))
    (F2 : ∀ t ∈ T, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ third T t.1 t.2.1 = t.2.2 ∧
      third T t.1 t.2.2 = t.2.1 ∧ third T t.2.1 t.1 = t.2.2 ∧ third T t.2.1 t.2.2 = t.1 ∧
      third T t.2.2 t.1 = t.2.1 ∧ third T t.2.2 t.2.1 = t.1)
    (a b c : Fin 19) : IsTriple T a b c ↔ a ≠ b ∧ third T a b = c := by
  constructor
  · intro h
    rcases h with h | h | h | h | h | h
    · obtain ⟨d1, d2, d3, e1, e2, e3, e4, e5, e6⟩ := F2 _ h
      exact ⟨d1, e1⟩
    · obtain ⟨d1, d2, d3, e1, e2, e3, e4, e5, e6⟩ := F2 _ h
      exact ⟨d2, e2⟩
    · obtain ⟨d1, d2, d3, e1, e2, e3, e4, e5, e6⟩ := F2 _ h
      exact ⟨Ne.symm d1, e3⟩
    · obtain ⟨d1, d2, d3, e1, e2, e3, e4, e5, e6⟩ := F2 _ h
      exact ⟨Ne.symm d2, e5⟩
    · obtain ⟨d1, d2, d3, e1, e2, e3, e4, e5, e6⟩ := F2 _ h
      exact ⟨d3, e4⟩
    · obtain ⟨d1, d2, d3, e1, e2, e3, e4, e5, e6⟩ := F2 _ h
      exact ⟨Ne.symm d3, e6⟩
  · rintro ⟨hab, rfl⟩
    exact F1 a b hab

theorem sts (T : List (Fin 19 × Fin 19 × Fin 19))
    (F1 : ∀ a b : Fin 19, a ≠ b → IsTriple T a b (third T a b))
    (F2 : ∀ t ∈ T, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ third T t.1 t.2.1 = t.2.2 ∧
      third T t.1 t.2.2 = t.2.1 ∧ third T t.2.1 t.1 = t.2.2 ∧ third T t.2.1 t.2.2 = t.1 ∧
      third T t.2.2 t.1 = t.2.1 ∧ third T t.2.2 t.2.1 = t.1) : IsSTS T := by
  refine ⟨fun t ht => ?_, fun a b hab => ⟨third T a b, (tri_iff T F1 F2 a b _).mpr ⟨hab, rfl⟩,
    fun y hy => ((tri_iff T F1 F2 a b y).mp hy).2.symm⟩⟩
  obtain ⟨d1, d2, d3, _⟩ := F2 t ht
  exact ⟨d1, d2, d3⟩

theorem veb (T : List (Fin 19 × Fin 19 × Fin 19))
    (F1 : ∀ a b : Fin 19, a ≠ b → IsTriple T a b (third T a b))
    (F2 : ∀ t ∈ T, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ third T t.1 t.2.1 = t.2.2 ∧
      third T t.1 t.2.2 = t.2.1 ∧ third T t.2.1 t.1 = t.2.2 ∧ third T t.2.1 t.2.2 = t.1 ∧
      third T t.2.2 t.1 = t.2.1 ∧ third T t.2.2 t.2.1 = t.1)
    (V0 : ∀ a t : Fin 19, (0 : Fin 19) ≠ a → t ≠ a → (0 : Fin 19) ≠ third T t a →
      t ≠ third T 0 a ∧ third T t (third T 0 a) = third T 0 (third T t a))
    (w : Fin 19 → Fin 19 × Fin 19 × Fin 19 × Fin 19 × Fin 19)
    (W : ∀ x : Fin 19, x ≠ 0 → IsTriple T x (w x).1 (w x).2.1 ∧ IsTriple T x (w x).2.2.1 (w x).2.2.2.1 ∧
      IsTriple T (w x).2.2.2.2 (w x).1 (w x).2.2.1 ∧
      ¬ IsTriple T (w x).2.2.2.2 (w x).2.1 (w x).2.2.2.1)
    (x : Fin 19) : IsVeblenPoint T x ↔ x = 0 := by
  constructor
  · intro hV
    by_contra hx
    obtain ⟨h1, h2, h3, h4⟩ := W x hx
    exact h4 (hV _ _ _ _ _ h1 h2 h3)
  · rintro rfl
    intro a b c d t h1 h2 h3
    obtain ⟨ha, rfl⟩ := (tri_iff T F1 F2 0 a b).mp h1
    obtain ⟨hc, rfl⟩ := (tri_iff T F1 F2 0 c d).mp h2
    obtain ⟨hta, rfl⟩ := (tri_iff T F1 F2 t a c).mp h3
    exact (tri_iff T F1 F2 t _ _).mpr (V0 a t ha hta hc)

theorem all (T : List (Fin 19 × Fin 19 × Fin 19))
    (w : Fin 19 → Fin 19 × Fin 19 × Fin 19 × Fin 19 × Fin 19)
    (h1 : chk1 T = true) (h2 : chk2 T = true) (h3 : chk3 T = true) (h4 : chk4 T w = true)
    (hl : T.length = 57) :
    IsSTS T ∧ T.length = 57 ∧ ∀ x : Fin 19, IsVeblenPoint T x ↔ x = 0 :=
  ⟨sts T (F1_of T h1) (F2_of T h2), hl,
    veb T (F1_of T h1) (F2_of T h2) (V0_of T h3) w (W_of T w h4)⟩

def w0 : Fin 19 → Fin 19 × Fin 19 × Fin 19 × Fin 19 × Fin 19 :=
  ![(0, 0, 0, 0, 0), (2, 3, 4, 7, 9), (1, 3, 4, 9, 7), (1, 2, 4, 8, 7), (1, 7, 2, 9, 3), (1, 9, 2, 8, 3), (1, 8, 2, 7, 3), (1, 4, 2, 6, 3), (1, 6, 2, 5, 3), (1, 5, 2, 4, 3), (2, 12, 4, 16, 9), (1, 12, 4, 18, 7), (1, 11, 4, 17, 7), (1, 16, 2, 18, 3), (1, 18, 2, 17, 3), (1, 17, 2, 16, 3), (1, 13, 2, 15, 3), (1, 15, 2, 14, 3), (1, 14, 2, 13, 3)]

theorem c1_0 : chk1 S0 = true := by decide +kernel

theorem c2_0 : chk2 S0 = true := by decide +kernel

theorem c3_0 : chk3 S0 = true := by decide +kernel

theorem c4_0 : chk4 S0 w0 = true := by decide +kernel

def w1 : Fin 19 → Fin 19 × Fin 19 × Fin 19 × Fin 19 × Fin 19 :=
  ![(0, 0, 0, 0, 0), (2, 3, 4, 7, 9), (1, 3, 4, 9, 7), (1, 2, 4, 8, 7), (1, 7, 2, 9, 3), (1, 9, 2, 8, 3), (1, 8, 2, 7, 3), (1, 4, 2, 6, 3), (1, 6, 2, 5, 3), (1, 5, 2, 4, 3), (2, 12, 4, 16, 9), (1, 12, 4, 18, 7), (1, 11, 4, 17, 7), (1, 16, 2, 18, 3), (1, 18, 2, 17, 3), (1, 17, 2, 16, 3), (1, 13, 2, 15, 3), (1, 15, 2, 14, 3), (1, 14, 2, 13, 3)]

theorem c1_1 : chk1 S1 = true := by decide +kernel

theorem c2_1 : chk2 S1 = true := by decide +kernel

theorem c3_1 : chk3 S1 = true := by decide +kernel

theorem c4_1 : chk4 S1 w1 = true := by decide +kernel

def w2 : Fin 19 → Fin 19 × Fin 19 × Fin 19 × Fin 19 × Fin 19 :=
  ![(0, 0, 0, 0, 0), (2, 3, 4, 7, 9), (1, 3, 4, 9, 7), (1, 2, 4, 8, 7), (1, 7, 2, 9, 3), (1, 9, 2, 8, 3), (1, 8, 2, 7, 3), (1, 4, 2, 6, 3), (1, 6, 2, 5, 3), (1, 5, 2, 4, 3), (2, 12, 4, 16, 9), (1, 12, 4, 18, 7), (1, 11, 4, 17, 7), (1, 16, 2, 18, 3), (1, 18, 2, 17, 3), (1, 17, 2, 16, 3), (1, 13, 2, 15, 3), (1, 15, 2, 14, 3), (1, 14, 2, 13, 3)]

theorem c1_2 : chk1 S2 = true := by decide +kernel

theorem c2_2 : chk2 S2 = true := by decide +kernel

theorem c3_2 : chk3 S2 = true := by decide +kernel

theorem c4_2 : chk4 S2 w2 = true := by decide +kernel

end Ax241116307

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_16307.main := by
  intro T hT
  rcases List.mem_cons.mp hT with rfl | hT
  · exact Ax241116307.all _ Ax241116307.w0 Ax241116307.c1_0 Ax241116307.c2_0 Ax241116307.c3_0
      Ax241116307.c4_0 rfl
  rcases List.mem_cons.mp hT with rfl | hT
  · exact Ax241116307.all _ Ax241116307.w1 Ax241116307.c1_1 Ax241116307.c2_1 Ax241116307.c3_1
      Ax241116307.c4_1 rfl
  rcases List.mem_cons.mp hT with rfl | hT
  · exact Ax241116307.all _ Ax241116307.w2 Ax241116307.c1_2 Ax241116307.c2_2 Ax241116307.c3_2
      Ax241116307.c4_2 rfl
  · exact absurd hT List.not_mem_nil
