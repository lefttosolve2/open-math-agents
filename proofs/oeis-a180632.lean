import OMAStatements.S_oeis_a180632
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

namespace OMA.P180632
open OMA.S_oeis_a180632

abbrev N6 (α : Type) := α × α × α × α × α × α

def g6 {α} (t : N6 α) : Fin 6 → α
  | ⟨0, _⟩ => t.1 | ⟨1, _⟩ => t.2.1 | ⟨2, _⟩ => t.2.2.1
  | ⟨3, _⟩ => t.2.2.2.1 | ⟨4, _⟩ => t.2.2.2.2.1 | ⟨5, _⟩ => t.2.2.2.2.2

def s6 {α} (t : N6 α) : Fin 6 → (α → α) → N6 α
  | ⟨0, _⟩, f => (f t.1, t.2)
  | ⟨1, _⟩, f => (t.1, f t.2.1, t.2.2)
  | ⟨2, _⟩, f => (t.1, t.2.1, f t.2.2.1, t.2.2.2)
  | ⟨3, _⟩, f => (t.1, t.2.1, t.2.2.1, f t.2.2.2.1, t.2.2.2.2)
  | ⟨4, _⟩, f => (t.1, t.2.1, t.2.2.1, t.2.2.2.1, f t.2.2.2.2.1, t.2.2.2.2.2)
  | ⟨5, _⟩, f => (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, f t.2.2.2.2.2)

lemma g6_s6 {α} (t : N6 α) (x y : Fin 6) (f : α → α) :
    g6 (s6 t x f) y = if y = x then f (g6 t x) else g6 t y := by
  fin_cases x <;> fin_cases y <;> rfl

def mk6 {α} (v : α) : N6 α := (v, v, v, v, v, v)

lemma g6_mk6 {α} (v : α) (x : Fin 6) : g6 (mk6 v) x = v := by
  fin_cases x <;> rfl

abbrev Trie := N6 (N6 (N6 (N6 (N6 Bool))))

def emp : Trie := mk6 (mk6 (mk6 (mk6 (mk6 false))))

def lk (t : Trie) (a b c d e : Fin 6) : Bool :=
  g6 (g6 (g6 (g6 (g6 t a) b) c) d) e

def ins (a b c d e : Fin 6) (t : Trie) : Trie :=
  s6 t a fun t => s6 t b fun t => s6 t c fun t => s6 t d fun t => s6 t e fun _ => true

lemma lk_emp (a b c d e : Fin 6) : lk emp a b c d e = false := by
  simp only [lk, emp, g6_mk6]

lemma lk_ins (x0 x1 x2 x3 x4 a b c d e : Fin 6) (t : Trie)
    (h : lk (ins x0 x1 x2 x3 x4 t) a b c d e = true) :
    (a = x0 ∧ b = x1 ∧ c = x2 ∧ d = x3 ∧ e = x4) ∨ lk t a b c d e = true := by
  unfold lk ins at h
  by_cases h0 : a = x0 <;> simp only [g6_s6, h0, ↓reduceIte] at h
  · by_cases h1 : b = x1 <;> simp only [g6_s6, h1, ↓reduceIte] at h
    · by_cases h2 : c = x2 <;> simp only [g6_s6, h2, ↓reduceIte] at h
      · by_cases h3 : d = x3 <;> simp only [g6_s6, h3, ↓reduceIte] at h
        · by_cases h4 : e = x4 <;> simp only [h4, ↓reduceIte] at h
          · exact .inl ⟨h0, h1, h2, h3, h4⟩
          · exact .inr (by simp only [lk, h0, h1, h2, h3, h])
        · exact .inr (by simp only [lk, h0, h1, h2, h])
      · exact .inr (by simp only [lk, h0, h1, h])
    · exact .inr (by simp only [lk, h0, h])
  · exact .inr h

def build : List (Fin 6) → Trie
  | x0 :: (x1 :: x2 :: x3 :: x4 :: x5 :: r) =>
    let t := build (x1 :: x2 :: x3 :: x4 :: x5 :: r)
    if x0.1 + x1.1 + x2.1 + x3.1 + x4.1 + x5.1 == 15 then ins x0 x1 x2 x3 x4 t else t
  | _ => emp

lemma mem_build (l : List (Fin 6)) (a b c d e f : Fin 6)
    (hs : a.1 + b.1 + c.1 + d.1 + e.1 + f.1 = 15)
    (h : lk (build l) a b c d e = true) :
    ∃ i, i + 6 ≤ l.length ∧ l[i]? = some a ∧ l[i + 1]? = some b ∧
      l[i + 2]? = some c ∧ l[i + 3]? = some d ∧ l[i + 4]? = some e ∧ l[i + 5]? = some f := by
  induction l with
  | nil => change lk emp a b c d e = true at h; rw [lk_emp] at h; contradiction
  | cons x0 tl ih =>
    rcases tl with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, r⟩⟩⟩⟩⟩
    · change lk emp a b c d e = true at h; rw [lk_emp] at h; contradiction
    · change lk emp a b c d e = true at h; rw [lk_emp] at h; contradiction
    · change lk emp a b c d e = true at h; rw [lk_emp] at h; contradiction
    · change lk emp a b c d e = true at h; rw [lk_emp] at h; contradiction
    · change lk emp a b c d e = true at h; rw [lk_emp] at h; contradiction
    · change lk (if x0.1 + x1.1 + x2.1 + x3.1 + x4.1 + x5.1 == 15 then
        ins x0 x1 x2 x3 x4 (build (x1 :: x2 :: x3 :: x4 :: x5 :: r)) else
        build (x1 :: x2 :: x3 :: x4 :: x5 :: r)) a b c d e = true at h
      split_ifs at h with hsum
      · rcases lk_ins _ _ _ _ _ _ _ _ _ _ _ h with ⟨rfl, rfl, rfl, rfl, rfl⟩ | h
        · have hf : x5 = f := Fin.ext (by simp only [beq_iff_eq] at hsum; omega)
          subst hf
          exact ⟨0, by simp, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · obtain ⟨i, hi, h0, h1, h2, h3, h4, h5⟩ := ih h
          exact ⟨i + 1, by simp only [List.length_cons] at hi ⊢; omega, h0, h1, h2, h3, h4, h5⟩
      · obtain ⟨i, hi, h0, h1, h2, h3, h4, h5⟩ := ih h
        exact ⟨i + 1, by simp only [List.length_cons] at hi ⊢; omega, h0, h1, h2, h3, h4, h5⟩

def f6 : List (Fin 6) := [0, 1, 2, 3, 4, 5]

def ok (t : Trie) : Bool :=
  f6.all fun a => f6.all fun b => (b == a) || f6.all fun c => (c == a || c == b) ||
    f6.all fun d => (d == a || d == b || d == c) ||
      f6.all fun e => (e == a || e == b || e == c || e == d) || lk t a b c d e

def w : List (Fin 6) := [
  0,1,2,3,4,5,0,1,2,3,4,0,5,1,2,3,4,0,1,5,2,3,4,0,1,2,5,3,4,0,2,1,5,3,4,0,2,5,1,3,
  4,0,2,5,3,1,4,0,2,5,3,4,1,0,2,5,3,4,0,1,2,3,5,4,0,1,2,3,0,4,5,1,2,3,0,4,1,5,2,3,
  0,4,1,2,5,3,0,4,1,2,3,5,0,4,1,2,3,0,5,4,1,2,3,0,1,4,5,2,3,0,1,4,2,5,3,0,1,4,2,3,
  5,0,1,4,2,3,0,5,1,4,2,3,0,1,5,4,2,3,0,1,2,4,5,3,0,1,2,4,3,5,0,1,2,4,3,0,5,1,2,4,
  3,0,1,5,2,4,3,0,1,2,5,4,3,0,2,1,5,4,3,2,0,1,5,3,4,2,0,5,1,3,2,4,0,5,1,3,2,0,4,5,
  1,3,2,0,5,4,1,3,2,0,5,1,4,3,2,0,5,1,3,4,2,0,5,3,1,4,2,0,3,5,1,4,2,0,3,1,5,4,2,0,
  3,1,4,5,2,0,3,1,4,2,5,0,3,1,4,2,0,5,3,4,1,2,0,3,5,4,1,2,0,3,4,5,1,2,0,3,4,1,5,2,
  0,3,4,1,2,5,0,3,4,1,2,0,5,3,4,2,1,0,5,3,4,2,0,1,5,3,2,4,0,1,5,3,2,0,4,1,5,3,2,0,
  1,4,5,3,2,1,0,4,5,3,1,2,0,4,3,5,1,2,0,4,3,1,5,2,0,4,3,1,2,5,0,4,3,1,2,0,5,4,3,1,
  2,0,4,5,3,1,0,2,4,5,3,1,0,4,2,5,1,3,0,4,2,5,1,0,3,4,2,5,1,0,4,3,2,5,1,0,4,2,3,5,
  1,0,2,4,3,5,1,0,2,3,4,5,1,0,2,3,5,4,1,0,2,3,5,1,4,0,2,3,5,1,0,4,2,5,3,1,0,4,5,2,
  3,1,0,5,4,2,3,1,0,5,2,4,3,1,0,5,2,3,4,1,0,5,2,3,1,4,0,5,2,3,1,0,4,5,3,2,1,4,0,5,
  3,2,1,4,5,0,3,2,1,4,5,3,0,2,1,4,5,3,2,0,1,5,4,3,2,1,0,5,4,3,2,1,5,0,4,2,3,1,5,0,
  2,4,3,1,5,0,2,3,4,1,5,0,2,3,1,4,5,0,2,3,1,5,4,0,2,3,1,5,0,4,2,1,3,5,4,0,2,1,3,5,
  4,2,0,1,3,5,2,4,0,1,3,5,2,0,4,1,3,5,2,0,1,4,3,5,2,1,0,4,3,5,2,1,4,0,3,5,2,1,4,3,
  0,5,2,1,4,3,5,0,2,1,4,3,5,2,0,1,3,4,5,2,1,0,3,4,5,2,1,3,0,4,5,2,1,3,4,0,5,2,1,3,
  4,5,0,2,1,3,4,5,2,0,1,3,5,4,2,1,0,3,5,4,2,1,3,0,5,4,2,1,3,5,0,4,2,1,5,3,0,4,2,1,
  5,0,3,4,2,1,5,0,4,3,2,1,5,4,0,3,2,5,1,4,0,3,2,5,4,1,0,3,2,4,5,1,0,3,2,4,1,5,0,3,
  2,4,1,0,5,3,2,4,1,0,3,5,2,4,1,0,3,2,5,4,0,1,3,2,5,0,4,1,3,2,5,0,1,4,3,2,5,0,1,3,
  4,2,5,0,1,3,2,4,5,0,1,3,2,5,4,0,3,1,2,4,5,0,3,1,2,4,0,5,3,1,2,4,0,3,5,1,2,4,0,3,
  1,5,2,4,0,3,1,2,5,4,0,3,2,1,5,4,3,0,2,5,1,4,3,0,2,5,4,1,3,0,2,4,5,1,3,0,2,4,1,5,
  3,0,2,4,1,3,5,0,2,4,1,3,0,5,2,4,1,3,0,2,5,4,3,1,0,2,5,4,3,0,1,2]

lemma w_ok : ok (build w) = true := rfl

lemma mem_f6 (x : Fin 6) : x ∈ f6 := by fin_cases x <;> decide

end OMA.P180632

open OMA.S_oeis_a180632 OMA.P180632 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a180632.main) := by
  intro h
  have hsp : IsSuperperm 6 w := fun σ => by
    have hok := w_ok
    simp only [ok, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    have hlk : lk (build w) (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) = true := by
      have h1 := hok (σ 0) (mem_f6 _)
      rcases h1 (σ 1) (mem_f6 _) with h | h2
      · exact absurd (σ.injective h) (by decide)
      rcases h2 (σ 2) (mem_f6 _) with (h | h) | h3
      · exact absurd (σ.injective h) (by decide)
      · exact absurd (σ.injective h) (by decide)
      rcases h3 (σ 3) (mem_f6 _) with ((h | h) | h) | h4
      · exact absurd (σ.injective h) (by decide)
      · exact absurd (σ.injective h) (by decide)
      · exact absurd (σ.injective h) (by decide)
      rcases h4 (σ 4) (mem_f6 _) with (((h | h) | h) | h) | h5
      · exact absurd (σ.injective h) (by decide)
      · exact absurd (σ.injective h) (by decide)
      · exact absurd (σ.injective h) (by decide)
      · exact absurd (σ.injective h) (by decide)
      exact h5
    have hsum : (σ 0).1 + (σ 1).1 + (σ 2).1 + (σ 3).1 + (σ 4).1 + (σ 5).1 = 15 := by
      have hs := Equiv.sum_comp σ Fin.val
      simpa [Fin.sum_univ_six, add_assoc] using hs
    obtain ⟨i, hi, h0, h1, h2, h3, h4, h5⟩ := mem_build w _ _ _ _ _ _ hsum hlk
    refine ⟨i, hi, fun j => ?_⟩
    fin_cases j <;> simp [h0, h1, h2, h3, h4, h5]
  have hle := (h 6 (by decide)).2 w hsp
  have sp (l : List (Fin 6)) : l.length = (l.take 150).length + (l.drop 150).length := by
    simpa only [List.length_append] using (congrArg List.length (List.take_append_drop 150 l)).symm
  let d1 := w.drop 150; let d2 := d1.drop 150; let d3 := d2.drop 150
  let d4 := d3.drop 150; let d5 := d4.drop 150
  have l0 : (w.take 150).length = 150 := rfl
  have l1 : (d1.take 150).length = 150 := rfl
  have l2 : (d2.take 150).length = 150 := rfl
  have l3 : (d3.take 150).length = 150 := rfl
  have l4 : (d4.take 150).length = 150 := rfl
  have l5 : d5.length = 122 := rfl
  have hlen2 : w.length = 872 := by
    have := sp w; have := sp d1; have := sp d2; have := sp d3; have := sp d4
    dsimp only [d1, d2, d3, d4, d5] at *; omega
  have ha : a007489 6 = 873 := by decide
  omega
