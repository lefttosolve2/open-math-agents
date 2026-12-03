import OMAStatements.S_arxiv_2511_08515
import Mathlib

open FirstOrder OMA.S_arxiv_2511_08515
open scoped FirstOrder

private lemma relMap_iff_of_indistinguishable {L : Language} {A : Type*} [L.Structure A]
    {n : ℕ} (r : L.Relations n) (y z : Fin n → A)
    (h : ∀ i : Fin n, Indistinguishable (L := L) (y i) (z i)) :
    Language.Structure.RelMap r y ↔ Language.Structure.RelMap r z := by
  let w : ℕ → Fin n → A := fun k i => if i.val < k then z i else y i
  have hstep : ∀ k : ℕ, k ≤ n →
      (Language.Structure.RelMap r y ↔ Language.Structure.RelMap r (w k)) := by
    intro k hk
    induction k with
    | zero =>
      have hw0 : w 0 = y := by ext i; simp [w]
      rw [hw0]
    | succ k ih =>
      have hkn : k < n := hk
      let idx : Fin n := ⟨k, hkn⟩
      have hwk : w k = Function.update (w k) idx (y idx) := by
        ext i
        by_cases hi : i = idx
        · subst hi; simp [w, idx]
        · simp [Function.update, hi]
      have hwk1 : w (k + 1) = Function.update (w k) idx (z idx) := by
        ext i
        by_cases hi : i = idx
        · subst hi; simp [w, idx]
        · simp only [w, Function.update, dif_neg hi]
          have hne : i.val ≠ k := fun hval => hi (Fin.ext hval)
          have hiff : i.val < k + 1 ↔ i.val < k := by omega
          simp [hiff]
      rw [ih (Nat.le_of_succ_le hk), hwk, hwk1]
      exact h idx r (w k) idx
  have hwn : w n = z := by
    ext i
    simp [w, i.isLt]
  rw [← hwn]
  exact hstep n le_rfl

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_08515.main := by
  intro L hrel A B _ _
  constructor
  · rintro ⟨f, hsurj, hfull⟩
    let g : B → A := fun b => Classical.choose (hsurj b)
    have hfg : ∀ b : B, f (g b) = b := fun b => Classical.choose_spec (hsurj b)
    have hginj : Function.Injective g := by
      intro b₁ b₂ h
      have := congrArg f h
      rwa [hfg, hfg] at this
    let e : B ↪[L] A := {
      toFun := g
      inj' := hginj
      map_fun' := fun {n} fn _ => IsEmpty.elim (hrel n) fn
      map_rel' := fun {n} r x => by
        rw [← hfull r (g ∘ x)]
        have hcomp : f ∘ (g ∘ x) = x := by
          ext i
          exact hfg (x i)
        rw [hcomp]
    }
    refine ⟨e, fun a _ => ⟨f a, ?_⟩⟩
    intro n r x i
    rw [← hfull r (Function.update x i a), ← hfull r (Function.update x i (e (f a)))]
    have heq : f ∘ Function.update x i a = f ∘ Function.update x i (e (f a)) := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp only [Function.comp_apply, Function.update_self]
        exact (hfg (f a)).symm
      · simp [Function.update, hj]
    rw [heq]
  · rintro ⟨e, htwin⟩
    classical
    let f : A → B := fun a =>
      if h : a ∈ Set.range e then
        Classical.choose h
      else
        Classical.choose (htwin a h)
    have hind : ∀ a : A, Indistinguishable (L := L) a (e (f a)) := by
      intro a
      by_cases h : a ∈ Set.range e
      · have hefa : e (f a) = a := by
          simp only [f, dif_pos h]
          exact Classical.choose_spec h
        rw [hefa]
        intro _ _ _
        exact Iff.rfl
      · simp only [f, dif_neg h]
        exact Classical.choose_spec (htwin a h)
    have hsurj : Function.Surjective f := by
      intro b
      refine ⟨e b, ?_⟩
      have hmem : e b ∈ Set.range e := ⟨b, rfl⟩
      have heq : e (f (e b)) = e b := by
        simp only [f, dif_pos hmem]
        exact Classical.choose_spec hmem
      exact e.injective heq
    have hfull : IsFull (L := L) f := by
      intro n r x
      rw [← e.map_rel']
      exact (relMap_iff_of_indistinguishable r x (e ∘ f ∘ x) fun i => hind (x i)).symm
    exact ⟨f, hsurj, hfull⟩
