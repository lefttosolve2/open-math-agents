import OMAStatements.S_mo_467929
import Mathlib

namespace OMA.X_mo_467929

open OMA.S_mo_467929 Finset

variable {n : ℕ}

abbrev Cards (n : ℕ) := Vertex n → Vertex n → Vertex n → Bool
abbrev Masks (n : ℕ) := EdgePos n → Mask n

abbrev Matches (A : Cards n) (t : Masks n) (i : Vertex n) :=
  {p : Lab n // ∀ e, (i ∈ (t e).val ↔ entry A i p e = true)}

abbrev Aut (A : Cards n) (i : Vertex n) :=
  {p : Lab n // ∀ x y, A i (p x) (p y) = A i x y}

lemma mem_column (A : Cards n) (u : Vertex n → Lab n) (e : EdgePos n) (i : Vertex n) :
    i ∈ column A u e ↔ entry A i (u i) e = true := by simp [column]

def masksOf (A : Cards n) (u : Coherent A) : Masks n :=
  fun e => ⟨column A u.1 e, u.2 e⟩

def unpack (A : Cards n) (b : Fiberwise A) : Coherent A :=
  ⟨fun i => (b.2 i).1, fun e => by
    have h : column A (fun i => (b.2 i).1) e = (b.1 e).val := by
      ext i
      exact (mem_column _ _ _ _).trans ((b.2 i).2 e).symm
    rw [h]
    exact (b.1 e).2⟩

def pack (A : Cards n) (u : Coherent A) : Fiberwise A :=
  ⟨masksOf A u, fun i => ⟨u.1 i, fun e => mem_column A u.1 e i⟩⟩

lemma matches_heq {A : Cards n} {t t' : Masks n} (ht : t = t')
    {p : ∀ i, Matches A t i} {p' : ∀ i, Matches A t' i}
    (he : ∀ i, (p i).1 = (p' i).1) : HEq p p' := by
  subst t'
  apply heq_of_eq
  funext i
  exact Subtype.ext (he i)

def coherence_equiv (A : Cards n) : Coherent A ≃ Fiberwise A where
  toFun := pack A
  invFun := unpack A
  left_inv u := by
    apply Subtype.ext
    rfl
  right_inv b := by
    have he : (pack A (unpack A b)).1 = b.1 := by
      funext e
      apply Subtype.ext
      ext i
      exact (mem_column A (unpack A b).1 e i).trans ((b.2 i).2 e).symm
    exact Sigma.ext he (matches_heq he (fun i => rfl))

lemma same_entries {A : Cards n} {t : Masks n} {i : Vertex n} (p q : Matches A t i) (e : EdgePos n) :
    entry A i p.1 e = entry A i q.1 e := by
  have h := (p.2 e).symm.trans (q.2 e)
  cases h₁ : entry A i p.1 e <;> cases h₂ : entry A i q.1 e <;> simp_all

def match_equiv_aut {A : Cards n} {t : Masks n} {i : Vertex n} (q : Matches A t i) :
    Aut A i ≃ Matches A t i where
  toFun p := ⟨q.1.trans p.1, fun e => by
    change i ∈ (t e).val ↔ A i (p.1 (q.1 e.1)) (p.1 (q.1 e.2)) = true
    rw [p.2]
    exact q.2 e⟩
  invFun p := ⟨q.1.symm.trans p.1, fun x y => by
    have h := same_entries p q (q.1.symm x, q.1.symm y)
    simpa [entry] using h⟩
  left_inv p := by
    apply Subtype.ext
    ext x
    simp
  right_inv p := by
    apply Subtype.ext
    ext x
    simp

lemma count_card (A : Cards n) : countCoherent A = Fintype.card (Coherent A) := by
  rw [countCoherent, Fintype.card_subtype]

lemma match_card (A : Cards n) (t : Masks n) (i : Vertex n) :
    matchCard A i t = Fintype.card (Matches A t i) := by
  rw [matchCard, Fintype.card_subtype]

lemma aut_card (A : Cards n) (i : Vertex n) : automs A i = Fintype.card (Aut A i) := by
  rw [automs, Fintype.card_subtype]

lemma automs_dvd_match (A : Cards n) (t : Masks n) (i : Vertex n) : automs A i ∣ matchCard A i t := by
  classical
  by_cases h : Nonempty (Matches A t i)
  · obtain ⟨q⟩ := h
    rw [aut_card, match_card, ← Fintype.card_congr (match_equiv_aut q)]
  · haveI : IsEmpty (Matches A t i) := not_nonempty_iff.mp h
    rw [match_card, Fintype.card_of_isEmpty]
    exact dvd_zero _

end OMA.X_mo_467929

open OMA.S_mo_467929 OMA.X_mo_467929 Finset

theorem OMA.solution : type_of% @OMA.S_mo_467929.main := by
  intro n _ A
  classical
  have he : countCoherent A = ∑ t : EdgePos n → Mask n, ∏ i : Vertex n, matchCard A i t := by
    rw [count_card, Fintype.card_congr (coherence_equiv A)]
    simp only [Fiberwise, Fintype.card_sigma, Fintype.card_pi, match_card]
  refine ⟨⟨coherence_equiv A⟩, he, ?_⟩
  rw [he]
  apply Finset.dvd_sum
  intro t _
  exact Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => automs_dvd_match A t i)
