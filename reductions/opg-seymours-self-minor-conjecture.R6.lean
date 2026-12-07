import OMAStatements.S_opg_seymours_self_minor_conjecture

/-! A universal vertex is adjacent to every other vertex. Removing all universal vertices and then adjoining a prescribed finite number of new universal vertices gives a normal form for the countable self-minor question. -/
namespace OMA.R_opg_seymours_self_minor_conjecture_R6
open OMA.S_opg_seymours_self_minor_conjecture

/-- A proper model of the nonuniversal core extends to the whole graph. If the core is finite, the infinite universal clique gives a shift directly. -/
def H1 : Prop := ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V),
  (∀ [Infinite (↥(G.universalVertsᶜ))], ∃ B, IsSelfMinorModel (G.induce G.universalVertsᶜ) B ∧
    IsProperModel (G.induce G.universalVertsᶜ) B) →
  ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B

/-- For any fixed finite k, properness on graphs with exactly k universal vertices suffices for graphs with none. -/
def H2 : Prop := ∀ k : ℕ,
  (∀ (W : Type) [Countable W] [Infinite W] (F : SimpleGraph W),
    (∃ e : Fin k ↪ W, ∀ w, F.IsUniversal w ↔ w ∈ Set.range e) →
    ∃ B, IsSelfMinorModel F B ∧ IsProperModel F B) →
  ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V),
    (∀ v, ¬ G.IsUniversal v) → ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B

/-- It remains to prove the conjecture for a single positive finite number of universal vertices, which may be chosen freely. -/
def H3 : Prop := ∃ k : ℕ, 0 < k ∧ ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V),
  (∃ e : Fin k ↪ V, ∀ v, G.IsUniversal v ↔ v ∈ Set.range e) →
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B

theorem main : H1 → H2 → H3 → type_of% @OMA.S_opg_seymours_self_minor_conjecture.main := by
  rintro h1 h2 ⟨k,_,hk⟩ V _ _ G
  apply h1 V G
  intro _
  apply h2 k hk
  intro v hv
  apply v.property
  intro w hw
  by_contra hn
  have hnon : w ∈ G.universalVertsᶜ := fun hu => hn (hu hw.symm).symm
  exact hn (hv (w:=⟨w,hnon⟩) (fun he => hw (congrArg Subtype.val he)))

end OMA.R_opg_seymours_self_minor_conjecture_R6
