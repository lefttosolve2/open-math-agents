import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1
import Mathlib.Tactic

/- Excluding the four configurations gives four universal constraints.
   Keep the packet rule and the five fixed colours. Neither additional
   assumption about consecutive triples at the ends is needed. -/
namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R2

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
  g 6 7 8 = true → g 6 7 9 = false → g 7 8 9 = false → g 5 6 7 = false → g 13 14 15 = false →
  g 10 11 12 = true → g 2 3 4 = true → False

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
  g 6 7 8 = true → g 6 7 9 = false → g 7 8 9 = false → g 5 6 7 = false → g 13 14 15 = false →
  g 10 11 12 = true → g 2 3 4 = false → False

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
  g 6 7 8 = true → g 6 7 9 = false → g 7 8 9 = false → g 5 6 7 = false → g 13 14 15 = false →
  g 10 11 12 = false → g 2 3 4 = true → False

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
  g 6 7 8 = true → g 6 7 9 = false → g 7 8 9 = false → g 5 6 7 = false → g 13 14 15 = false →
  g 10 11 12 = false → g 2 3 4 = false → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H4 := by
  intro q1 q2 q3 q4
  unfold OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H4
  dsimp only
  intro h hp p1 p2 p3 _ _ p4 p5
  apply Classical.byContradiction
  intro hno
  have h2 : ∀ a b c d e : Fin 16, a < b → b < c → c < d → d < e →
    ¬ (h a b c = true ∧ h b c d = true ∧ h c d e = true) := by
    intro a b c d e ab bc cd de vals
    apply hno
    exact Or.inl ⟨a,b,c,d,e,ab,bc,cd,de,vals⟩
  have h3 : ∀ a b c d e f : Fin 16, a < b → b < c → c < d → d < e → e < f →
    ¬ (h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) := by
    intro a b c d e f ab bc cd de ef vals
    apply hno
    exact Or.inr (Or.inl ⟨a,b,c,d,e,f,ab,bc,cd,de,ef,vals⟩)
  have h4 : ∀ a b c d e f : Fin 16, a < c → c < d → d < b → a < e → e < f → f < b →
    ¬ (h a c d = true ∧ h c d b = true ∧ h a e f = false ∧ h e f b = false) := by
    intro a b c d e f ac cd db ae ef fb vals
    apply hno
    exact Or.inr (Or.inr (Or.inl ⟨a,b,c,d,e,f,ac,cd,db,ae,ef,fb,vals⟩))
  have h5 : ∀ a b x d e f : Fin 16, a < x → x < b → a < d → d < e → e < f → f < b →
    ¬ (h a x b = true ∧ h a d e = false ∧ h d e f = false ∧ h e f b = false) := by
    intro a b x d e f ax xb ad de ef fb vals
    apply hno
    exact Or.inr (Or.inr (Or.inr (⟨a,b,x,d,e,f,ax,xb,ad,de,ef,fb,vals⟩)))
  cases hx : h 10 11 12
  · cases hy : h 2 3 4
    · exact q4 h hp h2 h3 h4 h5 p1 p2 p3 p4 p5 hx hy
    · exact q3 h hp h2 h3 h4 h5 p1 p2 p3 p4 p5 hx hy
  · cases hy : h 2 3 4
    · exact q2 h hp h2 h3 h4 h5 p1 p2 p3 p4 p5 hx hy
    · exact q1 h hp h2 h3 h4 h5 p1 p2 p3 p4 p5 hx hy

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R2
