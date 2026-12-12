import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R2_H3_R1_H2_R1
import Mathlib.Tactic

/- Split on g 10 11 12. Refine its true branch by g 0 1 3 and its false branch by g 0 1 2.
   Each refinement retains all eight original prescribed colours. -/
namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R2_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ g : Fin 16 → Fin 16 → Fin 16 → Bool,
  (∀ a b c d : Fin 16, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨ (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)) →
  (∀ a b c d e : Fin 16, a < b → b < c → c < d → d < e →
    ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true)) →
  (∀ a b c d e f : Fin 16, a < b → b < c → c < d → d < e → e < f →
    ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false)) →
  (∀ a b c d e f : Fin 16, a < c → c < d → d < b → a < e → e < f → f < b →
    ¬ (g a c d = true ∧ g c d b = true ∧ g a e f = false ∧ g e f b = false)) →
  (∀ a b x d e f : Fin 16, a < x → x < b → a < d → d < e → e < f → f < b →
    ¬ (g a x b = true ∧ g a d e = false ∧ g d e f = false ∧ g e f b = false)) →
  (∀ i : Fin 16, 0 < i → i < 15 → g 0 i 15 = false) →
  g 5 6 7 = true → g 6 7 8 = false → g 7 8 9 = false → g 8 9 10 = true → g 5 6 9 = false →
  g 6 9 10 = true → g 5 6 8 = true → g 3 4 5 = false →
  g 10 11 12 = true → g 0 1 3 = true → False

def H2 : Prop :=
  ∀ g : Fin 16 → Fin 16 → Fin 16 → Bool,
  (∀ a b c d : Fin 16, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨ (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)) →
  (∀ a b c d e : Fin 16, a < b → b < c → c < d → d < e →
    ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true)) →
  (∀ a b c d e f : Fin 16, a < b → b < c → c < d → d < e → e < f →
    ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false)) →
  (∀ a b c d e f : Fin 16, a < c → c < d → d < b → a < e → e < f → f < b →
    ¬ (g a c d = true ∧ g c d b = true ∧ g a e f = false ∧ g e f b = false)) →
  (∀ a b x d e f : Fin 16, a < x → x < b → a < d → d < e → e < f → f < b →
    ¬ (g a x b = true ∧ g a d e = false ∧ g d e f = false ∧ g e f b = false)) →
  (∀ i : Fin 16, 0 < i → i < 15 → g 0 i 15 = false) →
  g 5 6 7 = true → g 6 7 8 = false → g 7 8 9 = false → g 8 9 10 = true → g 5 6 9 = false →
  g 6 9 10 = true → g 5 6 8 = true → g 3 4 5 = false →
  g 10 11 12 = true → g 0 1 3 = false → False

def H3 : Prop :=
  ∀ g : Fin 16 → Fin 16 → Fin 16 → Bool,
  (∀ a b c d : Fin 16, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨ (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)) →
  (∀ a b c d e : Fin 16, a < b → b < c → c < d → d < e →
    ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true)) →
  (∀ a b c d e f : Fin 16, a < b → b < c → c < d → d < e → e < f →
    ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false)) →
  (∀ a b c d e f : Fin 16, a < c → c < d → d < b → a < e → e < f → f < b →
    ¬ (g a c d = true ∧ g c d b = true ∧ g a e f = false ∧ g e f b = false)) →
  (∀ a b x d e f : Fin 16, a < x → x < b → a < d → d < e → e < f → f < b →
    ¬ (g a x b = true ∧ g a d e = false ∧ g d e f = false ∧ g e f b = false)) →
  (∀ i : Fin 16, 0 < i → i < 15 → g 0 i 15 = false) →
  g 5 6 7 = true → g 6 7 8 = false → g 7 8 9 = false → g 8 9 10 = true → g 5 6 9 = false →
  g 6 9 10 = true → g 5 6 8 = true → g 3 4 5 = false →
  g 10 11 12 = false → g 0 1 2 = true → False

def H4 : Prop :=
  ∀ g : Fin 16 → Fin 16 → Fin 16 → Bool,
  (∀ a b c d : Fin 16, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨ (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)) →
  (∀ a b c d e : Fin 16, a < b → b < c → c < d → d < e →
    ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true)) →
  (∀ a b c d e f : Fin 16, a < b → b < c → c < d → d < e → e < f →
    ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false)) →
  (∀ a b c d e f : Fin 16, a < c → c < d → d < b → a < e → e < f → f < b →
    ¬ (g a c d = true ∧ g c d b = true ∧ g a e f = false ∧ g e f b = false)) →
  (∀ a b x d e f : Fin 16, a < x → x < b → a < d → d < e → e < f → f < b →
    ¬ (g a x b = true ∧ g a d e = false ∧ g d e f = false ∧ g e f b = false)) →
  (∀ i : Fin 16, 0 < i → i < 15 → g 0 i 15 = false) →
  g 5 6 7 = true → g 6 7 8 = false → g 7 8 9 = false → g 8 9 10 = true → g 5 6 9 = false →
  g 6 9 10 = true → g 5 6 8 = true → g 3 4 5 = false →
  g 10 11 12 = false → g 0 1 2 = false → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R2_H3_R1_H2_R1.H2 := by
  intro q1 q2 q3 q4 g h1 h2 h3 h4 h5 he p1 p2 p3 p4 p5 p6 p7 p8
  cases hx : g 10 11 12
  · cases hy : g 0 1 2
    · exact q4 g h1 h2 h3 h4 h5 he p1 p2 p3 p4 p5 p6 p7 p8 hx hy
    · exact q3 g h1 h2 h3 h4 h5 he p1 p2 p3 p4 p5 p6 p7 p8 hx hy
  · cases hy : g 0 1 3
    · exact q2 g h1 h2 h3 h4 h5 he p1 p2 p3 p4 p5 p6 p7 p8 hx hy
    · exact q1 g h1 h2 h3 h4 h5 he p1 p2 p3 p4 p5 p6 p7 p8 hx hy

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R2_H3_R1_H2_R1_H2_R1
