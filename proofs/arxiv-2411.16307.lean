import OMAStatements.S_arxiv_2411_16307
import Mathlib

open OMA.S_arxiv_2411_16307

namespace OMA.P_arxiv_2411_16307

set_option synthInstance.maxSize 1024 in
instance instDecIsTriple (T : List (Fin 19 × Fin 19 × Fin 19)) (a b c : Fin 19) :
    Decidable (IsTriple T a b c) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- The third point of the first column through `a` and `b` (`a` if there is none). -/
def third (T : List (Fin 19 × Fin 19 × Fin 19)) (a b : Fin 19) : Fin 19 :=
  match T.find? (fun t => (t.1 == a || t.2.1 == a || t.2.2 == a) &&
      (t.1 == b || t.2.1 == b || t.2.2 == b)) with
  | some t => if t.1 ≠ a ∧ t.1 ≠ b then t.1 else if t.2.1 ≠ a ∧ t.2.1 ≠ b then t.2.1 else t.2.2
  | none => a

/-- Columns have distinct entries, and `third` recovers each entry from the other two. -/
def ColOK (T : List (Fin 19 × Fin 19 × Fin 19)) : Prop :=
  ∀ t ∈ T, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
    third T t.1 t.2.1 = t.2.2 ∧ third T t.2.1 t.1 = t.2.2 ∧
    third T t.1 t.2.2 = t.2.1 ∧ third T t.2.2 t.1 = t.2.1 ∧
    third T t.2.1 t.2.2 = t.1 ∧ third T t.2.2 t.2.1 = t.1

instance (T : List (Fin 19 × Fin 19 × Fin 19)) : Decidable (ColOK T) := by
  unfold ColOK; infer_instance

/-- Witnesses that the points `y ≠ 0` are not Veblen points. -/
def wit : List (Fin 19 × Fin 19) :=
  [(0, 0), (2, 4), (1, 4), (1, 4), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (2, 4),
    (1, 4), (1, 4), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2)]

def w (y : Fin 19) : Fin 19 × Fin 19 := wit.getD y.val (0, 0)

theorem uniq {T : List (Fin 19 × Fin 19 × Fin 19)} (hT : ColOK T) {a b c : Fin 19}
    (h : IsTriple T a b c) : a ≠ b ∧ c = third T a b := by
  rcases h with h | h | h | h | h | h <;> have := hT _ h <;> simp only at this
  · exact ⟨this.1, this.2.2.2.1.symm⟩
  · exact ⟨this.2.1, this.2.2.2.2.2.1.symm⟩
  · exact ⟨fun e => this.1 e.symm, this.2.2.2.2.1.symm⟩
  · exact ⟨fun e => this.2.1 e.symm, this.2.2.2.2.2.2.1.symm⟩
  · exact ⟨this.2.2.1, this.2.2.2.2.2.2.2.1.symm⟩
  · exact ⟨fun e => this.2.2.1 e.symm, this.2.2.2.2.2.2.2.2.symm⟩

theorem isTriple_rot {T : List (Fin 19 × Fin 19 × Fin 19)} {a b c : Fin 19}
    (h : IsTriple T a b c) : IsTriple T b c a := by
  unfold IsTriple at *; tauto

theorem gen (T : List (Fin 19 × Fin 19 × Fin 19)) (hT : ColOK T)
    (hex : ∀ a b : Fin 19, a ≠ b → IsTriple T a b (third T a b))
    (hv : ∀ a c : Fin 19, 0 ≠ a → 0 ≠ c → a ≠ c →
      IsTriple T (third T a c) (third T 0 a) (third T 0 c))
    (hw : ∀ y : Fin 19, y ≠ 0 →
      IsTriple T y (w y).1 (third T y (w y).1) ∧ IsTriple T y (w y).2 (third T y (w y).2) ∧
      IsTriple T (third T (w y).1 (w y).2) (w y).1 (w y).2 ∧
      ¬ IsTriple T (third T (w y).1 (w y).2) (third T y (w y).1) (third T y (w y).2)) :
    IsSTS T ∧ ∀ x : Fin 19, IsVeblenPoint T x ↔ x = 0 := by
  refine ⟨⟨fun t ht => ⟨(hT t ht).1, (hT t ht).2.1, (hT t ht).2.2.1⟩, ?_⟩, ?_⟩
  · intro a b hab
    exact ⟨third T a b, hex a b hab, fun c hc => (uniq hT hc).2⟩
  · intro x
    constructor
    · intro hx
      by_contra hne
      obtain ⟨h1, h2, h3, h4⟩ := hw x hne
      exact h4 (hx _ _ _ _ _ h1 h2 h3)
    · rintro rfl a b c d t h1 h2 h3
      obtain ⟨hxa, rfl⟩ := uniq hT h1
      obtain ⟨hxc, rfl⟩ := uniq hT h2
      obtain ⟨hac, rfl⟩ := uniq hT (isTriple_rot h3)
      exact hv a c hxa hxc hac

set_option maxRecDepth 100000 in
theorem colOK0 : ColOK S0 := by decide +kernel
set_option maxRecDepth 100000 in
theorem colOK1 : ColOK S1 := by decide +kernel
set_option maxRecDepth 100000 in
theorem colOK2 : ColOK S2 := by decide +kernel

theorem ex0 : ∀ a b : Fin 19, a ≠ b → IsTriple S0 a b (third S0 a b) := by decide +kernel
theorem ex1 : ∀ a b : Fin 19, a ≠ b → IsTriple S1 a b (third S1 a b) := by decide +kernel
theorem ex2 : ∀ a b : Fin 19, a ≠ b → IsTriple S2 a b (third S2 a b) := by decide +kernel

theorem v0 : ∀ a c : Fin 19, 0 ≠ a → 0 ≠ c → a ≠ c →
    IsTriple S0 (third S0 a c) (third S0 0 a) (third S0 0 c) := by decide +kernel
theorem v1 : ∀ a c : Fin 19, 0 ≠ a → 0 ≠ c → a ≠ c →
    IsTriple S1 (third S1 a c) (third S1 0 a) (third S1 0 c) := by decide +kernel
theorem v2 : ∀ a c : Fin 19, 0 ≠ a → 0 ≠ c → a ≠ c →
    IsTriple S2 (third S2 a c) (third S2 0 a) (third S2 0 c) := by decide +kernel

theorem w0 : ∀ y : Fin 19, y ≠ 0 →
    IsTriple S0 y (w y).1 (third S0 y (w y).1) ∧ IsTriple S0 y (w y).2 (third S0 y (w y).2) ∧
    IsTriple S0 (third S0 (w y).1 (w y).2) (w y).1 (w y).2 ∧
    ¬ IsTriple S0 (third S0 (w y).1 (w y).2) (third S0 y (w y).1) (third S0 y (w y).2) := by
  decide +kernel
theorem w1 : ∀ y : Fin 19, y ≠ 0 →
    IsTriple S1 y (w y).1 (third S1 y (w y).1) ∧ IsTriple S1 y (w y).2 (third S1 y (w y).2) ∧
    IsTriple S1 (third S1 (w y).1 (w y).2) (w y).1 (w y).2 ∧
    ¬ IsTriple S1 (third S1 (w y).1 (w y).2) (third S1 y (w y).1) (third S1 y (w y).2) := by
  decide +kernel
theorem w2 : ∀ y : Fin 19, y ≠ 0 →
    IsTriple S2 y (w y).1 (third S2 y (w y).1) ∧ IsTriple S2 y (w y).2 (third S2 y (w y).2) ∧
    IsTriple S2 (third S2 (w y).1 (w y).2) (w y).1 (w y).2 ∧
    ¬ IsTriple S2 (third S2 (w y).1 (w y).2) (third S2 y (w y).1) (third S2 y (w y).2) := by
  decide +kernel

end OMA.P_arxiv_2411_16307

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_16307.main := by
  intro T hT
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl
  · obtain ⟨h1, h2⟩ := OMA.P_arxiv_2411_16307.gen S0 OMA.P_arxiv_2411_16307.colOK0
      OMA.P_arxiv_2411_16307.ex0 OMA.P_arxiv_2411_16307.v0 OMA.P_arxiv_2411_16307.w0
    exact ⟨h1, rfl, h2⟩
  · obtain ⟨h1, h2⟩ := OMA.P_arxiv_2411_16307.gen S1 OMA.P_arxiv_2411_16307.colOK1
      OMA.P_arxiv_2411_16307.ex1 OMA.P_arxiv_2411_16307.v1 OMA.P_arxiv_2411_16307.w1
    exact ⟨h1, rfl, h2⟩
  · obtain ⟨h1, h2⟩ := OMA.P_arxiv_2411_16307.gen S2 OMA.P_arxiv_2411_16307.colOK2
      OMA.P_arxiv_2411_16307.ex2 OMA.P_arxiv_2411_16307.v2 OMA.P_arxiv_2411_16307.w2
    exact ⟨h1, rfl, h2⟩
