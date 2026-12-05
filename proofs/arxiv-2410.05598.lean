import OMAStatements.S_arxiv_2410_05598
import Mathlib

open OMA.S_arxiv_2410_05598


lemma cm_mk {A B : Type*} [AddCommMonoid A] [AddCommMonoid B] (M : A →+ B) (a : A)
    (b : (⊤ : AddSubmonoid A)) :
    completionMap M (AddLocalization.mk a b) = AddLocalization.mk (M a) ⟨M b, AddSubmonoid.mem_top _⟩ := by
  rw [completionMap, AddLocalization.mk_eq_addMonoidOf_mk', AddSubmonoid.LocalizationMap.map_mk',
    ← AddLocalization.mk_eq_addMonoidOf_mk']

theorem X_main : ∀ {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    (M : A →+ B) (unit : A) (hinj : Function.Injective M)
    (hstable : ∀ a b : A, (∃ s : B, M a + s = M b + s) →
      ∃ n : ℕ, M a + n • M unit = M b + n • M unit),
    Function.Injective (completionMap M) := by
  intro A B _ _ M unit hinj hstable x y hxy
  induction x using AddLocalization.induction_on with
  | H p =>
  induction y using AddLocalization.induction_on with
  | H q =>
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  rw [cm_mk, cm_mk, AddLocalization.mk_eq_mk_iff, AddLocalization.r_iff_exists] at hxy
  obtain ⟨⟨s, hsm⟩, hs⟩ := hxy
  dsimp only at hs
  obtain ⟨n, hn⟩ := hstable ((d : A) + a) ((b : A) + c) ⟨s, by rw [map_add, map_add]; rw [add_comm]; rw [hs]; abel⟩
  have : (d : A) + a + n • unit = (b : A) + c + n • unit := by
    apply hinj; simpa [map_add, map_nsmul] using hn
  rw [AddLocalization.mk_eq_mk_iff, AddLocalization.r_iff_exists]
  refine ⟨⟨n • unit, AddSubmonoid.mem_top _⟩, ?_⟩
  simp only
  rw [add_comm, this]; abel


theorem OMA.solution : type_of% @OMA.S_arxiv_2410_05598.main := X_main
