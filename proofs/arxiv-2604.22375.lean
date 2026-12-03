import OMAStatements.S_arxiv_2604_22375
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_22375.main := by
  intro G _ S _ hinv hsurj
  let f : FreeMonoid S →* G := FreeMonoid.lift ((↑) : S → G)
  have hofList_append : ∀ l₁ l₂ : List S,
      f (FreeMonoid.ofList (l₁ ++ l₂)) = f (FreeMonoid.ofList l₁) * f (FreeMonoid.ofList l₂) := by
    intro l₁ l₂
    rw [FreeMonoid.ofList_append, map_mul]
  constructor
  · intro ⟨σ, hfin, M, hM⟩
    let word : G → List S := fun g => FreeMonoid.toList (Classical.choose (hsurj g))
    have hword : ∀ g : G, f (FreeMonoid.ofList (word g)) = g := fun g => by
      simpa [word, f] using Classical.choose_spec (hsurj g)
    let invWord : List S → List S := fun l => (l.map (fun s => ⟨s.1⁻¹, hinv s.2⟩)).reverse
    have hinvWord : ∀ l : List S, f (FreeMonoid.ofList (invWord l)) = (f (FreeMonoid.ofList l))⁻¹ := by
      intro l
      induction l with
      | nil => simp [invWord, f]
      | cons a l ih =>
        simp only [invWord, List.map_cons, List.reverse_cons]
        rw [hofList_append, ih]
        have hcons : f (FreeMonoid.ofList (a :: l)) = a.1 * f (FreeMonoid.ofList l) := by
          rw [show a :: l = [a] ++ l from rfl, hofList_append]
          simp [f]
        have hsing : f (FreeMonoid.ofList [⟨a.1⁻¹, hinv a.2⟩]) = a.1⁻¹ := by
          simp [f]
        rw [hsing, hcons, mul_inv_rev]
    let φ : G → σ := fun g => M.eval (word g)
    have hinj : Function.Injective φ := by
      intro g h hgh
      have hmem1 : word g ++ invWord (word g) ∈ M.accepts := by
        rw [hM]
        show f (FreeMonoid.ofList (word g ++ invWord (word g))) = 1
        rw [hofList_append, hinvWord, hword, mul_inv_cancel]
      have heval_eq : M.eval (word h ++ invWord (word g)) = M.eval (word g ++ invWord (word g)) := by
        simp only [DFA.eval, DFA.evalFrom_of_append]
        change M.evalFrom (φ h) (invWord (word g)) = M.evalFrom (φ g) (invWord (word g))
        rw [hgh]
      have hmem2 : word h ++ invWord (word g) ∈ M.accepts := by
        rw [DFA.mem_accepts, heval_eq]
        exact hmem1
      rw [hM] at hmem2
      have hmul : h * g⁻¹ = 1 := by
        have h1 : f (FreeMonoid.ofList (word h ++ invWord (word g))) = 1 := hmem2
        rwa [hofList_append, hinvWord, hword, hword] at h1
      exact (mul_inv_eq_one.mp hmul).symm
    exact Finite.of_injective φ hinj
  · intro hfinG
    have : Fintype G := Fintype.ofFinite G
    let M : DFA S G := {
      step := fun g s => g * s.1
      start := 1
      accept := {1}
    }
    have hevalFrom : ∀ (g : G) (w : List S),
        M.evalFrom g w = g * f (FreeMonoid.ofList w) := by
      intro g w
      induction w generalizing g with
      | nil => simp [M, f]
      | cons a l ih =>
        simp only [DFA.evalFrom_cons, ih]
        have hcons : f (FreeMonoid.ofList (a :: l)) = a.1 * f (FreeMonoid.ofList l) := by
          rw [show a :: l = [a] ++ l from rfl, hofList_append]
          simp [f]
        rw [hcons, mul_assoc]
    refine ⟨G, ‹Fintype G›, M, ?_⟩
    ext w
    rw [DFA.mem_accepts, DFA.eval, hevalFrom, one_mul]
    rfl
