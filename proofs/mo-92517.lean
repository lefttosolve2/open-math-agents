import OMAStatements.S_mo_92517
import Mathlib

namespace H92517

variable {V : Type} (H : SimpleGraph V)

abbrev XX (V : Type) := V ⊕ (Sym2 V × ℕ)

def opn (U : Set (XX V)) : Prop :=
  ∀ v, Sum.inl v ∈ U → ∃ N : ℕ, ∀ w, H.Adj v w → ∀ n, N ≤ n → Sum.inr (s(v, w), n) ∈ U

abbrev top : TopologicalSpace (XX V) where
  IsOpen := opn H
  isOpen_univ := fun _ _ => ⟨0, fun _ _ _ _ => trivial⟩
  isOpen_inter := fun U W hU hW v hv => by
    obtain ⟨N1, h1⟩ := hU v hv.1
    obtain ⟨N2, h2⟩ := hW v hv.2
    exact ⟨max N1 N2, fun w hw n hn =>
      ⟨h1 w hw n (le_of_max_le_left hn), h2 w hw n (le_of_max_le_right hn)⟩⟩
  isOpen_sUnion := fun S hS v hv => by
    obtain ⟨U, hUS, hvU⟩ := hv
    obtain ⟨N, h⟩ := hS U hUS v hvU
    exact ⟨N, fun w hw n hn => ⟨U, hUS, h w hw n hn⟩⟩

def nb (v : V) (N : ℕ) : Set (XX V) :=
  {x | x = Sum.inl v ∨ ∃ w n, H.Adj v w ∧ N ≤ n ∧ x = Sum.inr (s(v, w), n)}

lemma nb_open (v : V) (N : ℕ) : opn H (nb H v N) := by
  intro v' hv'
  rcases hv' with h | ⟨w, n, -, -, h⟩
  · cases h
    exact ⟨N, fun w hw n hn => Or.inr ⟨w, n, hw, hn, rfl⟩⟩
  · cases h

lemma single_open (p : Sym2 V × ℕ) : opn H ({Sum.inr p} : Set (XX V)) := by
  intro v hv
  cases hv

lemma not_sep_of_adj {u v : V} (huv : H.Adj u v) :
    ¬ @SeparatedNhds _ (top H) ({Sum.inl u} : Set (XX V)) {Sum.inl v} := by
  rintro ⟨U, W, hU, hW, hsU, hsW, hd⟩
  obtain ⟨N1, h1⟩ := hU u (hsU rfl)
  obtain ⟨N2, h2⟩ := hW v (hsW rfl)
  have a1 := h1 v huv (max N1 N2) (le_max_left _ _)
  have a2 := h2 u huv.symm (max N1 N2) (le_max_right _ _)
  rw [Sym2.eq_swap] at a2
  exact Set.disjoint_left.mp hd a1 a2

lemma sep_of_not_adj {u v : V} (hne : u ≠ v) (huv : ¬ H.Adj u v) :
    @SeparatedNhds _ (top H) ({Sum.inl u} : Set (XX V)) {Sum.inl v} := by
  refine ⟨nb H u 0, nb H v 0, nb_open H u 0, nb_open H v 0, ?_, ?_, ?_⟩
  · intro x hx; rw [Set.mem_singleton_iff] at hx; exact Or.inl hx
  · intro x hx; rw [Set.mem_singleton_iff] at hx; exact Or.inl hx
  · rw [Set.disjoint_left]
    intro x hx1 hx2
    rcases hx1 with h1 | ⟨w1, n1, hw1, -, h1⟩ <;> rcases hx2 with h2 | ⟨w2, n2, hw2, -, h2⟩
    · subst h1; cases h2; exact hne rfl
    · subst h1; cases h2
    · subst h1; cases h2
    · subst h1
      simp only [Sum.inr.injEq, Prod.mk.injEq] at h2
      rcases Sym2.eq_iff.mp h2.1 with ⟨h, -⟩ | ⟨h, h'⟩
      · exact hne h
      · subst h'; exact huv hw1

lemma sep_inr (p : Sym2 V × ℕ) (y : XX V) (hy : Sum.inr p ≠ y) :
    @SeparatedNhds _ (top H) ({Sum.inr p} : Set (XX V)) {y} := by
  rcases y with v | q
  · refine ⟨{Sum.inr p}, nb H v (p.2 + 1), single_open H p, nb_open H v _, le_rfl, ?_, ?_⟩
    · intro x hx; rw [Set.mem_singleton_iff] at hx; exact Or.inl hx
    · rw [Set.disjoint_left]
      intro x hx1 hx2
      rw [Set.mem_singleton_iff] at hx1
      subst hx1
      rcases hx2 with h | ⟨w, n, -, hn, h⟩
      · cases h
      · simp only [Sum.inr.injEq] at h
        subst h
        simp at hn
  · refine ⟨{Sum.inr p}, {Sum.inr q}, single_open H p, single_open H q, le_rfl, le_rfl, ?_⟩
    rw [Set.disjoint_singleton]
    exact hy

end H92517

theorem OMA.solution : type_of% @OMA.S_mo_92517.main := by
  intro V H
  refine ⟨H92517.XX V, H92517.top H, Sum.inl, Sum.inl_injective, ?_, ?_⟩
  · intro u v
    constructor
    · rintro ⟨hne, hns⟩
      by_contra hadj
      have huv : u ≠ v := fun h => hne (by rw [h])
      exact hns (H92517.sep_of_not_adj H huv hadj)
    · intro hadj
      refine ⟨fun h => H.ne_of_adj hadj (Sum.inl_injective h), H92517.not_sep_of_adj H hadj⟩
  · intro x hx y hxy
    rcases x with v | p
    · exact hx ⟨v, rfl⟩
    · exact hxy.2 (H92517.sep_inr H p y hxy.1)
