import OMAStatements.S_mse_4781908
import Mathlib

theorem OMA.proj_dom {V : Type} [DecidableEq V] (G : SimpleGraph V) (D : Finset (V × Bool))
    (hD : OMA.S_mse_4781908.dominates (OMA.S_mse_4781908.doubled G) D) :
    OMA.S_mse_4781908.dominates G (D.image Prod.fst) := by
  intro v
  obtain ⟨u, hu, h⟩ := hD (v, false)
  refine ⟨u.1, Finset.mem_image_of_mem _ hu, ?_⟩
  rcases h with h | h
  · left; rw [h]
  · rcases h with h | h
    · right; exact h
    · left; exact h.1

theorem OMA.lift_dom {V : Type} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (b : Bool)
    (hS : OMA.S_mse_4781908.dominates G S) :
    OMA.S_mse_4781908.dominates (OMA.S_mse_4781908.doubled G)
      (S.image (fun v => ((v, b) : V × Bool))) := by
  intro v
  obtain ⟨u, hu, h⟩ := hS v.1
  refine ⟨(u, b), Finset.mem_image_of_mem _ hu, ?_⟩
  rcases h with h | h
  · by_cases hb : b = v.2
    · left; exact Prod.ext h hb
    · right; exact Or.inr ⟨h, hb⟩
  · right; exact Or.inl h

theorem OMA.solution : type_of% @OMA.S_mse_4781908.main := by
  intro V _ G k
  constructor
  · rintro ⟨S, hS, hk⟩
    refine ⟨S.image (fun v => ((v, false) : V × Bool)), S.image (fun v => ((v, true) : V × Bool)),
      OMA.lift_dom G S false hS, OMA.lift_dom G S true hS, ?_⟩
    have h1 : (S.image (fun v => ((v, false) : V × Bool))).card = S.card :=
      Finset.card_image_of_injective _ (fun a b h => by simpa using h)
    have h2 : (S.image (fun v => ((v, true) : V × Bool))).card = S.card :=
      Finset.card_image_of_injective _ (fun a b h => by simpa using h)
    have h3 : (S.image (fun v => ((v, false) : V × Bool))) ∩
        (S.image (fun v => ((v, true) : V × Bool))) = ∅ := by
      ext x
      constructor
      · intro hx
        rw [Finset.mem_inter, Finset.mem_image, Finset.mem_image] at hx
        obtain ⟨⟨a, _, rfl⟩, ⟨b, _, hb⟩⟩ := hx
        simp at hb
      · intro hx
        simp at hx
    rw [h1, h2, h3, Finset.card_empty]
    omega
  · rintro ⟨A, B, hA, hB, hk⟩
    by_cases h : A.card ≤ B.card
    · refine ⟨A.image Prod.fst, OMA.proj_dom G A hA, ?_⟩
      have := Finset.card_image_le (s := A) (f := Prod.fst)
      omega
    · refine ⟨B.image Prod.fst, OMA.proj_dom G B hB, ?_⟩
      have := Finset.card_image_le (s := B) (f := Prod.fst)
      omega
