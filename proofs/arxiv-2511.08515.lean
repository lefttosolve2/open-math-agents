import OMAStatements.S_arxiv_2511_08515
import Mathlib

open FirstOrder FirstOrder.Language

theorem OMA.chain_2511 {L : Language} {A : Type*} [L.Structure A] {n : ℕ} (r : L.Relations n)
    (x y : Fin n → A)
    (h : ∀ i, OMA.S_arxiv_2511_08515.Indistinguishable (L := L) (x i) (y i)) :
    Structure.RelMap r x ↔ Structure.RelMap r y := by
  classical
  let z : ℕ → Fin n → A := fun m i => if i.val < m then y i else x i
  have hz0 : z 0 = x := by funext i; simp [z]
  have hzn : z n = y := by funext i; simp [z, i.isLt]
  have step : ∀ m, Structure.RelMap r (z m) ↔ Structure.RelMap r (z (m + 1)) := by
    intro m
    by_cases hm : m < n
    · have e1 : z m = Function.update (z m) ⟨m, hm⟩ (x ⟨m, hm⟩) := by
        funext i
        by_cases hi : i = ⟨m, hm⟩
        · subst hi; simp [z]
        · rw [Function.update_of_ne hi]
      have e2 : z (m + 1) = Function.update (z m) ⟨m, hm⟩ (y ⟨m, hm⟩) := by
        funext i
        by_cases hi : i = ⟨m, hm⟩
        · subst hi; simp [z]
        · rw [Function.update_of_ne hi]
          have : i.val ≠ m := fun h' => hi (Fin.ext h')
          simp only [z]
          by_cases h1 : i.val < m
          · rw [if_pos h1, if_pos (by omega)]
          · rw [if_neg h1, if_neg (by omega)]
      rw [e2]
      conv_lhs => rw [e1]
      exact h ⟨m, hm⟩ r (z m) ⟨m, hm⟩
    · have : z m = z (m + 1) := by
        funext i; simp only [z]; rw [if_pos (by omega), if_pos (by omega)]
      rw [this]
  have hall : ∀ m, Structure.RelMap r x ↔ Structure.RelMap r (z m) := by
    intro m
    induction m with
    | zero => rw [hz0]
    | succ m ih => exact ih.trans (step m)
  rw [hall n, hzn]

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_08515.main := by
  intro L _ A B _ _
  classical
  constructor
  · rintro ⟨f, hf, hfull⟩
    let g : B → A := Function.surjInv hf
    have hfg : ∀ b, f (g b) = b := Function.surjInv_eq hf
    let e : B ↪[L] A :=
      { toFun := g
        inj' := Function.injective_surjInv hf
        map_fun' := fun {n} F => isEmptyElim F
        map_rel' := fun {n} r x => by
          rw [← hfull r (g ∘ x)]
          have : f ∘ g ∘ x = x := by funext i; simp [hfg]
          rw [this] }
    refine ⟨e, fun a _ => ⟨f a, ?_⟩⟩
    intro n r x i
    rw [← hfull r, ← hfull r (Function.update x i (e (f a))), Function.comp_update, Function.comp_update]
    have : f (e (f a)) = f a := hfg (f a)
    rw [this]
  · rintro ⟨e, he⟩
    let f : A → B := fun a => if h : a ∈ Set.range e then Classical.choose h
      else Classical.choose (he a h)
    have hfe : ∀ b, f (e b) = b := by
      intro b
      have h : e b ∈ Set.range e := ⟨b, rfl⟩
      simp only [f, dif_pos h]
      exact e.injective (Classical.choose_spec h)
    have hind : ∀ (a : A) {n : ℕ} (r : L.Relations n) (x : Fin n → A) (i : Fin n),
        Structure.RelMap r (Function.update x i a) ↔ Structure.RelMap r (Function.update x i (e (f a))) := by
      intro a n r x i
      by_cases h : a ∈ Set.range e
      · have : e (f a) = a := by simp only [f, dif_pos h]; exact Classical.choose_spec h
        rw [this]
      · have hfa : f a = Classical.choose (he a h) := by simp only [f, dif_neg h]
        rw [hfa]
        exact Classical.choose_spec (he a h) r x i
    refine ⟨f, fun b => ⟨e b, hfe b⟩, ?_⟩
    intro n r x
    rw [← e.map_rel r (f ∘ x)]
    exact (OMA.chain_2511 r x (e ∘ f ∘ x) (fun i => fun {_} r' z j => hind (x i) r' z j)).symm
