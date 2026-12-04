import OMAStatements.S_arxiv_2604_22375

namespace OMA.P_arxiv_2604_22375

open OMA.S_arxiv_2604_22375

theorem solution : type_of% @OMA.S_arxiv_2604_22375.main := by
  intro G _ S hS_fin hS_inv hsurj
  let eval : List S → G := fun w => FreeMonoid.lift ((↑) : S → G) (FreeMonoid.ofList w)
  have heval_nil : eval [] = 1 := rfl
  have heval_append : ∀ u v : List S, eval (u ++ v) = eval u * eval v := fun u v => by
    simp [eval]
  constructor
  · rintro ⟨Q, hQ_fin, M, hM⟩
    let _ : Fintype Q := hQ_fin
    -- For each g : G, pick a word w g with eval (w g) = g
    have hex : ∀ g : G, ∃ w : List S, eval w = g := fun g => by
      obtain ⟨x, hx⟩ := hsurj g
      exact ⟨FreeMonoid.toList x, hx⟩
    choose w hw using hex
    -- Map G → Q via g ↦ M.eval (w g) is injective!
    have hinj : Function.Injective (fun g : G => M.eval (w g)) := by
      intro g₁ g₂ heq
      -- Since eval (w g₁ ++ w g₁⁻¹) = 1, w g₁ ++ w g₁⁻¹ ∈ M.accepts
      have h1 : w g₁ ++ w g₁⁻¹ ∈ M.accepts := by
        rw [hM]
        change eval (w g₁ ++ w g₁⁻¹) = 1
        rw [heval_append, hw g₁, hw g₁⁻¹, mul_inv_cancel]
      have h2 : w g₂ ++ w g₁⁻¹ ∈ M.accepts := by
        simp only [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append] at h1 ⊢
        change M.evalFrom M.start (w g₁) = M.evalFrom M.start (w g₂) at heq
        rwa [← heq]
      rw [hM] at h2
      change eval (w g₂ ++ w g₁⁻¹) = 1 at h2
      rw [heval_append, hw g₂, hw g₁⁻¹] at h2
      exact (mul_inv_eq_one.mp h2).symm
    exact Finite.of_injective (fun g : G => M.eval (w g)) hinj
  · intro hG_fin
    let _ : Fintype G := Fintype.ofFinite G
    let M : DFA S G :=
      { step := fun g s => g * s.1
        start := 1
        accept := {1} }
    have hM_eval : ∀ (g : G) (w : List S), M.evalFrom g w = g * eval w := by
      intro g w
      induction w generalizing g with
      | nil => simp [M, eval]
      | cons s t ih =>
        simp only [DFA.evalFrom_cons, M, ih]
        have hcons : eval (s :: t) = s.1 * eval t := by
          change eval ([s] ++ t) = s.1 * eval t
          rw [heval_append]
          simp [eval]
        rw [hcons, mul_assoc]
    refine ⟨G, inferInstance, M, ?_⟩
    ext w
    simp only [DFA.mem_accepts, DFA.eval, hM_eval, one_mul, M, Set.mem_singleton_iff]
    rfl

end OMA.P_arxiv_2604_22375

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_22375.main :=
  OMA.P_arxiv_2604_22375.solution
