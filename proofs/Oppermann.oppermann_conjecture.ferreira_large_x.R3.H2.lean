import OMAReductions.R_Oppermann_oppermann_conjecture_ferreira_large_x_R3
import Mathlib

/-! Disjoint empty windows from failed halves of the Oppermann intervals. -/

open Finset Filter

def q1 (P : ℕ → Prop) (a b : ℕ) : Prop := ∃ p, a < p ∧ p < b ∧ P p
def q2 (P : ℕ → Prop) (x : ℕ) : Prop :=
  q1 P (x*(x-1)) (x^2) ∧ q1 P (x^2) (x*(x+1))

noncomputable def q3 (P : ℕ → Prop) (h : ℕ) : Finset ℕ := by
  classical exact (Ico (2*h) (4*h)).filter (fun x => ¬ q2 P x)

noncomputable def q4 (P : ℕ → Prop) (h : ℕ) : Finset ℕ := by
  classical
  exact (Ico (2*h*(2*h-1)) ((4*h)^2)).filter (fun a => ¬ ∃ p, a < p ∧ p ≤ a+h ∧ P p)

private noncomputable def q5 (P : ℕ → Prop) (x : ℕ) : ℕ := by
  classical exact if q1 P (x*(x-1)) (x^2) then x^2 else x*(x-1)

private lemma q6 (x : ℕ) (hx : 1 ≤ x) : x*(x-1)+x = x^2 := by
  obtain ⟨y, rfl⟩ : ∃ y, x = y+1 := ⟨x-1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring

private lemma q7 {P : ℕ → Prop} {x h j : ℕ} (hx : 2*h ≤ x) (hj : j < h) :
    x*(x-1) ≤ q5 P x+j ∧ q5 P x+j < x*(x+1) := by
  have he := q6 x (by omega)
  have he' : x*(x+1)=x^2+x := by ring
  classical
  unfold q5
  split <;> omega

private lemma q8 {x y : ℕ} (hlt : x < y) : x*(x+1) ≤ y*(y-1) := by
  rw [Nat.mul_comm y]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem q9 (P : ℕ → Prop) (h : ℕ) : (q3 P h).card * h ≤ (q4 P h).card := by
  classical
  let f : ℕ × ℕ → ℕ := fun z => q5 P z.1 + z.2
  have dom {x j : ℕ} (hz : (x,j) ∈ (q3 P h) ×ˢ range h) :
      (2*h ≤ x ∧ x < 4*h) ∧ ¬ q2 P x ∧ j < h := by
    simpa [q3, and_assoc] using hz
  have hb : ∀ {x y i j : ℕ}, (x,i) ∈ (q3 P h) ×ˢ range h →
      (y,j) ∈ (q3 P h) ×ˢ range h → x < y → f (x,i) < f (y,j) := by
    intro x y i j hi hj hxy
    obtain ⟨⟨hx,_⟩,_,hi'⟩ := dom hi
    obtain ⟨⟨hy,_⟩,_,hj'⟩ := dom hj
    exact lt_of_lt_of_le (q7 (P:=P) hx hi').2
      ((q8 hxy).trans (q7 (P:=P) hy hj').1)
  have hc := Finset.card_le_card_of_injOn (s := (q3 P h) ×ˢ range h) (t := q4 P h) f (by
    rintro ⟨x,j⟩ hz
    obtain ⟨⟨hx,hx'⟩,hbad,hj⟩ := dom hz
    have H := q7 (P:=P) hx hj
    have Hl : 2*h*(2*h-1) ≤ x*(x-1) := Nat.mul_le_mul hx (by omega)
    have Hu : x*(x+1) ≤ (4*h)^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)
    change q5 P x+j ∈ q4 P h
    simp only [q4, mem_filter, mem_Ico]
    refine ⟨⟨Hl.trans H.1, lt_of_lt_of_le H.2 Hu⟩, ?_⟩
    rintro ⟨p,hp,hp',hP⟩
    have he := q6 x (by omega)
    have he' : x*(x+1)=x^2+x := by ring
    unfold q5 at hp hp'
    by_cases h : q1 P (x*(x-1)) (x^2)
    · rw [if_pos h] at hp hp'
      exact hbad ⟨h, p, by omega, by omega, hP⟩
    · rw [if_neg h] at hp hp'
      exact h ⟨p, by omega, by omega, hP⟩) (by
    rintro ⟨x,i⟩ hx ⟨y,j⟩ hy he
    have eq : x = y := by
      rcases lt_trichotomy x y with h | h | h
      · exact False.elim ((hb hx hy h).ne he)
      · exact h
      · exact False.elim ((hb hy hx h).ne he.symm)
    subst y
    change q5 P x + i = q5 P x + j at he
    simp [Nat.add_left_cancel he])
  simpa using hc


theorem OMA.solution : OMA.R_Oppermann_oppermann_conjecture_ferreira_large_x_R3.H2 := by
  unfold OMA.R_Oppermann_oppermann_conjecture_ferreira_large_x_R3.H2
  intro h
  classical
  have E : q4 Nat.Prime h =
      (Finset.Ico (2*h*(2*h-1)) ((4*h)^2)).filter
        (fun a => ¬ ∃ p ∈ Finset.Ioc a (a+h), Nat.Prime p) := by
    ext a
    simp only [q4, Finset.mem_filter, Finset.mem_Ioc, and_assoc]
  have B : q3 Nat.Prime h = (Finset.Ico (2*h) (4*h)).filter
      (fun x => ¬ ((∃ p ∈ Finset.Ioo (x*(x-1)) (x^2), Nat.Prime p) ∧
                   (∃ p ∈ Finset.Ioo (x^2) (x*(x+1)), Nat.Prime p))) := by
    ext x
    unfold q3
    rw [@Finset.mem_filter _ _ _ _ _, @Finset.mem_filter _ _ _ _ _]
    simp only [q2, q1, Finset.mem_Ioo, and_assoc]
  simpa only [B, E] using q9 Nat.Prime h
