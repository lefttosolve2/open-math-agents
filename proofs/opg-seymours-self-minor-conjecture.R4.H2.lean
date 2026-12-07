import OMAReductions.R_opg_seymours_self_minor_conjecture_R4

-- Credit: @para1lel

namespace MarkedHole
open OMA.S_opg_seymours_self_minor_conjecture
variable {V : Type*} {G : SimpleGraph V}

def Compared (G : SimpleGraph V) (s t : Finset V) : Prop :=
  ∃ B : V → Set V, IsSelfMinorModel G B ∧ ∀ v, v ∉ s → ∃ x ∈ B v, x ∉ t

def Exposed (B : V → Set V) (x : V) : Prop := ¬ ∃ v, B v = {x}

theorem exposed_iff {B : V → Set V} (h : IsSelfMinorModel G B) (x : V) :
    Exposed B x ↔ (∀ v, x ∉ B v) ∨ ∃ v, x ∈ B v ∧ (B v).Nontrivial := by
  classical
  constructor
  · intro hx
    by_cases hn : ∃ v, x ∈ B v
    · obtain ⟨v,hv⟩ := hn
      right; refine ⟨v,hv,?_⟩
      by_contra! hs
      apply hx; exact ⟨v,hs.eq_singleton_of_mem hv⟩
    · exact Or.inl (by simpa using hn)
  · rintro (h0|⟨v,hv,hn⟩) ⟨w,hw⟩
    · exact h0 w (by simp [hw])
    · have hxw : x ∈ B w := by simp [hw]
      have he : v = w := by by_contra ne; exact Set.disjoint_left.mp (h.2.1 ne) hv hxw
      subst w; simp [hw] at hn

theorem cardinal {B : V → Set V} (h : IsSelfMinorModel G B) {s t : Finset V}
    (hm : ∀ v, v ∉ s → ∃ x ∈ B v, x ∉ t) :
    ∃ u ⊆ t, t.card ≤ s.card + u.card ∧ ∀ x ∈ u, Exposed B x := by
  classical
  let f (v : V) : V := (h.1 v).nonempty.some.val
  have hf (v : V) : f v ∈ B v := (h.1 v).nonempty.some.property
  refine ⟨t \ s.image f, Finset.sdiff_subset, ?_, ?_⟩
  · have h1 := Finset.card_le_card_sdiff_add_card (s := t) (t := s.image f)
    have h2 := Finset.card_image_le (s := s) (f := f)
    omega
  · intro x hx ⟨v,hv⟩
    obtain ⟨hxt,hxs⟩ := Finset.mem_sdiff.mp hx
    have he : f v = x := by simpa [hv] using hf v
    by_cases hs : v ∈ s
    · exact hxs (Finset.mem_image.mpr ⟨v,hs,he⟩)
    · obtain ⟨y,hy,hy'⟩ := hm v hs
      have : y = x := by simpa [hv] using hy
      exact hy' (this ▸ hxt)

/-- Vertices which are covered by a singleton branch in every self-model. -/
def Rigid (G : SimpleGraph V) : Set V := {x | ∀ B, IsSelfMinorModel G B → ¬ Exposed B x}

def CofiniteComparison (G : SimpleGraph V) : Prop :=
  ∀ s : ℕ → Finset V, ∃ i j, i < j ∧ Compared G (s i) (s j)

noncomputable def holes {W : Type*} (f : ℕ ↪ W) (step n : ℕ) : Finset W :=
  (Finset.range (step*n)).map f

theorem many {S : Set V} (hS : S.Infinite) (hw : CofiniteComparison G) (k : ℕ) :
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ ∃ u : Finset V, k ≤ u.card ∧
      ∀ x ∈ u, x ∈ S ∧ Exposed B x := by
  classical
  let f := hS.natEmbedding.trans (Function.Embedding.subtype S)
  obtain ⟨i,j,hij,B,hB,hm⟩ := hw (holes f k)
  obtain ⟨u,hu,hc,he⟩ := cardinal hB hm
  simp only [holes,Finset.card_map,Finset.card_range] at hc
  have hk := Nat.mul_le_mul_left k (show i+1 ≤ j by omega)
  rw [Nat.mul_add,Nat.mul_one] at hk
  refine ⟨B,hB,u,by omega,fun x hx => ⟨?_,he x hx⟩⟩
  obtain ⟨n,_,rfl⟩ := Finset.mem_map.mp (hu hx)
  exact ((Set.Infinite.natEmbedding S hS) n).property

theorem proper_of_comparison [Infinite V] (hw : CofiniteComparison G) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B := by
  obtain ⟨B,hB,u,hu,he⟩ := many (G := G) (Set.infinite_univ : (Set.univ : Set V).Infinite) hw 1
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < u.card)
  rcases (exposed_iff hB x).1 (he x hx).2 with hm|⟨v,_,hn⟩
  · exact ⟨B,hB,.inl ⟨x,hm⟩⟩
  · exact ⟨B,hB,.inr (.inl ⟨v,hn⟩)⟩
end MarkedHole

theorem OMA.solution : OMA.R_opg_seymours_self_minor_conjecture_R4.H2 :=
  fun _ _ _ _ hw => MarkedHole.proper_of_comparison hw
