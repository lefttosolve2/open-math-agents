import OMAStatements.S_mo_134642
import Mathlib.Data.Int.Init

open CategoryTheory

private theorem integerFamily {E : ℤ → Type*}
    (e : ∀ k, E k ≃ E (k + 1)) (x : E 0) :
    ∃! f : ∀ k, E k, f 0 = x ∧ ∀ k, f (k + 1) = e k (f k) := by
  let forward (k : ℤ) (_ : 0 ≤ k) (y : E k) : E (k + 1) := e k y
  let backward (k : ℤ) (_ : k ≤ 0) (y : E k) : E (k - 1) :=
    (e (k - 1)).symm (cast (congrArg E (show k = k - 1 + 1 by omega)) y)
  let f (k : ℤ) : E k := k.inductionOn' 0 x forward backward
  have base : f 0 = x := Int.inductionOn'_self
  have cast_apply (g : ∀ k, E k) {i j : ℤ} (h : i = j) :
      cast (congrArg E h) (g i) = g j := by
    cases h
    rfl
  have step : ∀ k, f (k + 1) = e k (f k) := by
    intro k
    by_cases hk : 0 ≤ k
    · exact Int.inductionOn'_add_one hk
    · have neg (j : ℤ) (hj : j ≤ 0) (i : ℤ) (hi : j - 1 = i) :
          f (i + 1) = e i (f i) := by
        subst i
        have h : f (j - 1) = backward j hj (f j) := Int.inductionOn'_sub_one hj
        rw [h]
        change f (j - 1 + 1) =
          e (j - 1) ((e (j - 1)).symm (cast (congrArg E (show j = j - 1 + 1 by omega)) (f j)))
        rw [Equiv.apply_symm_apply]
        exact (cast_apply f (show j = j - 1 + 1 by omega)).symm
      exact neg (k + 1) (by omega) k (by omega)
  refine ⟨f, ⟨base, step⟩, ?_⟩
  intro g hg
  funext k
  refine k.inductionOn' 0 (hg.1.trans base.symm) ?_ ?_
  · intro j _ hj
    rw [hg.2 j, step j, hj]
  · intro j _ hj
    apply (e (j - 1)).injective
    rw [← hg.2 (j - 1), ← step (j - 1)]
    exact ((cast_apply g (show j = j - 1 + 1 by omega)).symm.trans
      ((congrArg (cast (congrArg E (show j = j - 1 + 1 by omega))) hj).trans
        (cast_apply f (show j = j - 1 + 1 by omega))))

theorem OMA.solution : type_of% @OMA.S_mo_134642.main := by
  intro A _ F G adjF adjG η₀
  let E (k : ℤ) := F (2 * k) ⟶ G (2 * k)
  let O (k : ℤ) := G (2 * k + 1) ⟶ F (2 * k + 1)
  let first (k : ℤ) : E k ≃ O k := conjugateEquiv (adjG (2 * k)) (adjF (2 * k))
  let h (k : ℤ) : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
  let second (k : ℤ) : O k ≃ E (k + 1) :=
    (conjugateEquiv (adjF (2 * k + 1)) (adjG (2 * k + 1))).trans
      ((eqToIso (congrArg F (h k))).homCongr (eqToIso (congrArg G (h k))))
  let e (k : ℤ) := (first k).trans (second k)
  obtain ⟨f, hf, unique⟩ := integerFamily e η₀
  refine ⟨⟨f, fun k => first k (f k)⟩, ⟨hf.1, fun _ => rfl, hf.2⟩, ?_⟩
  rintro ⟨g, o⟩ ⟨hg, ho, hs⟩
  change g 0 = η₀ at hg
  change ∀ k, o k = first k (g k) at ho
  change ∀ k, g (k + 1) = second k (o k) at hs
  have he : g = f := unique g ⟨hg, fun k => (hs k).trans (congrArg (second k) (ho k))⟩
  subst g
  exact Prod.ext rfl (funext ho)
