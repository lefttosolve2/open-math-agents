import OMAStatements.S_mo_91959

namespace OMA.X_mo_91959

/-- The ten increasing triples of positions. -/
def tr : List (Fin 5 × Fin 5 × Fin 5) :=
  [(0,1,2),(0,1,3),(0,1,4),(0,2,3),(0,2,4),(0,3,4),(1,2,3),(1,2,4),(1,3,4),(2,3,4)]

def monoB (x : Fin 5 → Fin 5) (t : Fin 5 × Fin 5 × Fin 5) : Bool :=
  decide ((x t.1 < x t.2.1 ∧ x t.2.1 < x t.2.2) ∨ (x t.2.2 < x t.2.1 ∧ x t.2.1 < x t.1))

def distinct5 (a b c d e : Fin 5) : Bool :=
  a != b && a != c && a != d && a != e && b != c && b != d && b != e && c != d && c != e && d != e

def good (x : Fin 5 → Fin 5) : Bool :=
  tr.all fun t => !(decide (t.1 = 0) && decide (t.2.1 ≠ 1) && monoB x t) ||
    tr.any fun t' => decide (t' ≠ t) && monoB x t'

set_option maxRecDepth 100000 in
lemma key : ∀ a b c d e : Fin 5, (!distinct5 a b c d e || good ![a, b, c, d, e]) = true := by
  decide

set_option maxRecDepth 100000 in
lemma mem_tr : ∀ a b c : Fin 5, a < b → b < c → (a, b, c) ∈ tr := by decide

set_option maxRecDepth 100000 in
lemma inc_tr : ∀ t ∈ tr, t.1 < t.2.1 ∧ t.2.1 < t.2.2 := by decide

lemma key3 (R : Fin 5 → Fin 5 → Prop) (x y z : Fin 5) (h1 : R x y) (h2 : R y z)
    (htr : ∀ a b c, R a b → R b c → R a c) :
    ∀ a b : Fin 3, a < b → R (![x, y, z] a) (![x, y, z] b) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;>
    first | exact absurd hab (by decide) | exact h1 | exact h2 | exact htr _ _ _ h1 h2

end OMA.X_mo_91959

open OMA.X_mo_91959 in
theorem OMA.solution : type_of% @OMA.S_mo_91959.main := by
  intro s f hf H hz
  by_contra h1
  push Not at h1
  have hinc := hf.1
  have f0 : f 0 = 0 := by
    obtain ⟨i, hi⟩ := hz
    have : f 0 ≤ f i := by
      by_cases h : i = 0
      · rw [h]
      · exact le_of_lt (hinc 0 i (by
          rcases Fin.pos_iff_ne_zero.mpr h with h'; exact h'))
    rw [hi] at this
    exact Fin.le_zero_iff.mp this
  have hx : (![s 0, s 1, s 2, s 3, s 4] : Fin 5 → Fin 5) = fun i => s i := by
    funext i; fin_cases i <;> rfl
  have ht : (f 0, f 1, f 2) ∈ tr := mem_tr _ _ _ (hinc 0 1 (by decide)) (hinc 1 2 (by decide))
  have hm : monoB ![s 0, s 1, s 2, s 3, s 4] (f 0, f 1, f 2) = true := by
    rw [hx]
    simp only [monoB, decide_eq_true_eq]
    rcases hf.2 with h | h
    · exact Or.inl ⟨h 0 1 (by decide), h 1 2 (by decide)⟩
    · exact Or.inr ⟨h 1 2 (by decide), h 0 1 (by decide)⟩
  have hdist : distinct5 (s 0) (s 1) (s 2) (s 3) (s 4) = true := by
    simp [distinct5, s.injective.ne_iff]
  have hg := key (s 0) (s 1) (s 2) (s 3) (s 4)
  rw [hdist, Bool.not_true, Bool.false_or] at hg
  have hall := List.all_eq_true.mp hg _ ht
  have hcond : (decide ((f 0, f 1, f 2).1 = 0) && decide ((f 0, f 1, f 2).2.1 ≠ 1) &&
      monoB ![s 0, s 1, s 2, s 3, s 4] (f 0, f 1, f 2)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨f0, h1 1⟩, hm⟩
  rw [hcond, Bool.not_true, Bool.false_or] at hall
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hall
  obtain ⟨t', ht', hne, hm'⟩ := hall
  rw [hx] at hm'
  simp only [monoB, decide_eq_true_eq] at hm'
  obtain ⟨a1, a2⟩ := inc_tr t' ht'
  let g : Fin 3 → Fin 5 := ![t'.1, t'.2.1, t'.2.2]
  have hg : OMA.S_mo_91959.MonoAt s g := by
    refine ⟨key3 (· < ·) _ _ _ a1 a2 (fun _ _ _ => lt_trans), ?_⟩
    rcases hm' with h | h
    · exact Or.inl (key3 (fun p q => s p < s q) _ _ _ h.1 h.2 (fun _ _ _ => lt_trans))
    · exact Or.inr (key3 (fun p q => s q < s p) _ _ _ h.2 h.1 (fun _ _ _ h1 h2 => lt_trans h2 h1))
  have hgf := H g hg
  apply hne
  have e0 : t'.1 = f 0 := congrFun hgf 0
  have e1 : t'.2.1 = f 1 := congrFun hgf 1
  have e2 : t'.2.2 = f 2 := congrFun hgf 2
  exact Prod.ext e0 (Prod.ext e1 e2)
