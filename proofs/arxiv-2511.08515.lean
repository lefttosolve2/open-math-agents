import OMAStatements.S_arxiv_2511_08515
import Mathlib

namespace Ax251108515

open FirstOrder OMA.S_arxiv_2511_08515

def mixv {A : Type*} {n : ℕ} (k : ℕ) (x y : Fin n → A) : Fin n → A :=
  fun i => if i.val < k then y i else x i

theorem mixv_zero {A : Type*} {n : ℕ} (x y : Fin n → A) : mixv 0 x y = x := by
  funext i
  simp [mixv]

theorem mixv_top {A : Type*} {n : ℕ} (x y : Fin n → A) : mixv n x y = y := by
  funext i
  simp [mixv, i.2]

theorem mixv_at {A : Type*} {n : ℕ} (k : ℕ) (hk : k < n) (x y : Fin n → A) :
    mixv k x y ⟨k, hk⟩ = x ⟨k, hk⟩ := by
  simp [mixv]

theorem mixv_succ {A : Type*} {n : ℕ} (k : ℕ) (hk : k < n) (x y : Fin n → A) :
    mixv (k + 1) x y = Function.update (mixv k x y) ⟨k, hk⟩ (y ⟨k, hk⟩) := by
  classical
  funext i
  by_cases hi : i = ⟨k, hk⟩
  · subst hi
    simp [mixv]
  · rw [Function.update_of_ne hi]
    have hne : i.val ≠ k := fun h => hi (Fin.ext h)
    by_cases h1 : i.val < k
    · have h2 : i.val < k + 1 := by omega
      simp [mixv, h1, h2]
    · have h2 : ¬ i.val < k + 1 := by omega
      simp [mixv, h1, h2]

theorem swap_lemma {L : Language} {A : Type*} [L.Structure A] {n : ℕ} (r : L.Relations n)
    (x y : Fin n → A) (h : ∀ i, x i = y i ∨ Indistinguishable (L := L) (x i) (y i)) :
    Language.Structure.RelMap r x ↔ Language.Structure.RelMap r y := by
  classical
  have key : ∀ k : ℕ, k ≤ n →
      (Language.Structure.RelMap r x ↔ Language.Structure.RelMap r (mixv k x y)) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [mixv_zero]
    | succ k ih =>
      intro hk
      have hk' : k < n := hk
      rw [ih hk'.le, mixv_succ k hk']
      have hz := mixv_at k hk' x y
      rcases h ⟨k, hk'⟩ with heq | hind
      · rw [← heq, ← hz, Function.update_eq_self]
      · have h3 := hind r (mixv k x y) ⟨k, hk'⟩
        rw [← hz, Function.update_eq_self] at h3
        exact h3
  have h4 := key n le_rfl
  rw [mixv_top] at h4
  exact h4

theorem main' (L : Language) [L.IsRelational] (A B : Type*) [L.Structure A] [L.Structure B] :
    (∃ f : A → B, Function.Surjective f ∧ IsFull (L := L) f) ↔
      ∃ e : B ↪[L] A, ∀ a : A, a ∉ Set.range e →
        ∃ b : B, Indistinguishable (L := L) a (e b) := by
  classical
  constructor
  · rintro ⟨f, hf, hfull⟩
    have hg : ∀ b, f (Function.surjInv hf b) = b := Function.surjInv_eq hf
    have hrel : ∀ {n : ℕ} (r : L.Relations n) (x : Fin n → B),
        Language.Structure.RelMap r (Function.surjInv hf ∘ x) ↔ Language.Structure.RelMap r x := by
      intro n r x
      have h1 := hfull r (Function.surjInv hf ∘ x)
      have h2 : f ∘ (Function.surjInv hf ∘ x) = x := by
        funext i
        exact hg (x i)
      rw [h2] at h1
      exact h1.symm
    refine ⟨⟨⟨Function.surjInv hf, Function.injective_surjInv hf⟩,
      fun {n} fn x => isEmptyElim fn, fun {n} r x => hrel r x⟩, ?_⟩
    intro a _
    refine ⟨f a, ?_⟩
    intro n r x i
    show Language.Structure.RelMap r (Function.update x i a)
      ↔ Language.Structure.RelMap r (Function.update x i (Function.surjInv hf (f a)))
    rw [← hfull r (Function.update x i a),
      ← hfull r (Function.update x i (Function.surjInv hf (f a))),
      Function.comp_update, Function.comp_update, hg]
  · rintro ⟨e, hne⟩
    let f : A → B := fun a =>
      if h : a ∈ Set.range e then h.choose else (hne a h).choose
    have P1 : ∀ b, f (e b) = b := by
      intro b
      have hmem : e b ∈ Set.range e := ⟨b, rfl⟩
      have h1 : f (e b) = hmem.choose := dif_pos hmem
      rw [h1]
      exact e.injective hmem.choose_spec
    have P2 : ∀ a, a = e (f a) ∨ Indistinguishable (L := L) a (e (f a)) := by
      intro a
      by_cases hmem : a ∈ Set.range e
      · left
        have h1 : f a = hmem.choose := dif_pos hmem
        rw [h1]
        exact hmem.choose_spec.symm
      · right
        have h1 : f a = (hne a hmem).choose := dif_neg hmem
        rw [h1]
        intro n r x i
        exact (hne a hmem).choose_spec r x i
    refine ⟨f, fun b => ⟨e b, P1 b⟩, ?_⟩
    intro n r x
    have h1 := e.map_rel r (f ∘ x)
    have h2 := swap_lemma r x (e ∘ (f ∘ x)) (fun i => P2 (x i))
    exact h1.symm.trans h2.symm

end Ax251108515

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_08515.main := fun L _ A B _ _ => Ax251108515.main' L A B
