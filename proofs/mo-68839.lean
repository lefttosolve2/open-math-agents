import OMAStatements.S_mo_68839
import Mathlib

namespace OMA.P_mo_68839
open OMA.S_mo_68839

theorem p1 {G : Type*} [Group G] (C : ℕ → Type*) [∀ n, AddCommGroup (C n)]
    (d : ∀ n, C n →+ C (n + 1)) (act : ∀ n, G → C n →+ C n)
    (hC : IsEquivComplex C d act) (n : ℕ) :
    Equivalence (CohomRel d n) ∧
    ∃ Hact : G → Cohom d n → Cohom d n,
      (∀ g (x : Cocycles d n) (hx : d (n + 1) (act (n + 1) g x.1) = 0),
        Hact g (Quot.mk _ x) = Quot.mk _ ⟨act (n + 1) g x.1, hx⟩) ∧
      (∀ c, Hact 1 c = c) ∧
      (∀ g h c, Hact (g * h) c = Hact g (Hact h c)) := by
  obtain ⟨hdd, h1, hmul, hda⟩ := hC
  have coc : ∀ g (x : Cocycles d n), d (n + 1) (act (n + 1) g x.1) = 0 := by
    intro g x; rw [hda, x.2, map_zero]
  refine ⟨⟨fun x => ⟨0, by simp⟩, fun ⟨z, hz⟩ => ⟨-z, by rw [map_neg, hz, neg_sub]⟩,
    fun ⟨z1, h1'⟩ ⟨z2, h2'⟩ => ⟨z1 + z2, by rw [map_add, h1', h2']; abel⟩⟩, ?_⟩
  refine ⟨fun g => Quot.lift (fun x => Quot.mk _ ⟨act (n + 1) g x.1, coc g x⟩)
    (fun x y ⟨z, hz⟩ => Quot.sound ⟨act n g z, by simp only; rw [hda, hz, map_sub]⟩),
    fun g x hx => rfl, ?_, ?_⟩
  · intro c
    induction c using Quot.ind with
    | mk x => exact congrArg (Quot.mk _) (Subtype.ext (h1 _ _))
  · intro g h c
    induction c using Quot.ind with
    | mk x => exact congrArg (Quot.mk _) (Subtype.ext (hmul _ _ _ _))

theorem p2 {G : Type*} [Group G]
      (C D : ℕ → Type*) [∀ n, AddCommGroup (C n)] [∀ n, AddCommGroup (D n)]
      (dC : ∀ n, C n →+ C (n + 1)) (actC : ∀ n, G → C n →+ C n)
      (dD : ∀ n, D n →+ D (n + 1)) (actD : ∀ n, G → D n →+ D n)
      (hC : IsEquivComplex C dC actC) (hD : IsEquivComplex D dD actD)
      (f : ∀ n, C n →+ D n) (hf : IsEquivCochainMap dC actC dD actD f)
      (n : ℕ) (HactC : G → Cohom dC n → Cohom dC n) (HactD : G → Cohom dD n → Cohom dD n)
      (sC : ∀ g (x : Cocycles dC n) (hx : dC (n + 1) (actC (n + 1) g x.1) = 0),
          HactC g (Quot.mk _ x) = Quot.mk _ ⟨actC (n + 1) g x.1, hx⟩)
      (sD : ∀ g (y : Cocycles dD n) (hy : dD (n + 1) (actD (n + 1) g y.1) = 0),
          HactD g (Quot.mk _ y) = Quot.mk _ ⟨actD (n + 1) g y.1, hy⟩) :
        ∃ Hf : Cohom dC n → Cohom dD n,
          (∀ (x : Cocycles dC n) (hx : dD (n + 1) (f (n + 1) x.1) = 0),
            Hf (Quot.mk _ x) = Quot.mk _ ⟨f (n + 1) x.1, hx⟩) ∧
          (∀ g c, Hf (HactC g c) = HactD g (Hf c)) ∧
          (∀ (f' : ∀ n, C n →+ D n) (Hf' : Cohom dC n → Cohom dD n),
            (∀ (x : Cocycles dC n) (hx : dD (n + 1) (f' (n + 1) x.1) = 0),
              Hf' (Quot.mk _ x) = Quot.mk _ ⟨f' (n + 1) x.1, hx⟩) →
            (∀ (x : Cocycles dC n), dD (n + 1) (f' (n + 1) x.1) = 0) →
            (∃ (h : ∀ m, C (m + 1) →+ D m),
              ∀ x : C (n + 1), f (n + 1) x - f' (n + 1) x =
                dD n (h n x) + h (n + 1) (dC (n + 1) x)) →
            ∀ c, Hf c = Hf' c) ∧
          (∀ Hinv : Cohom dD n → Cohom dC n,
            (∀ c, Hinv (Hf c) = c) → (∀ c, Hf (Hinv c) = c) →
            ∀ g c, Hinv (HactD g c) = HactC g (Hinv c)) := by
  obtain ⟨_, _, _, hdaC⟩ := hC
  obtain ⟨_, _, _, hdaD⟩ := hD
  obtain ⟨hfd, hfa⟩ := hf
  have coc : ∀ (x : Cocycles dC n), dD (n + 1) (f (n + 1) x.1) = 0 := by
    intro x; rw [hfd, x.2, map_zero]
  have cocC : ∀ g (x : Cocycles dC n), dC (n + 1) (actC (n + 1) g x.1) = 0 := by
    intro g x; rw [hdaC, x.2, map_zero]
  have cocD : ∀ g (y : Cocycles dD n), dD (n + 1) (actD (n + 1) g y.1) = 0 := by
    intro g y; rw [hdaD, y.2, map_zero]
  let Hf : Cohom dC n → Cohom dD n := Quot.lift (fun x => Quot.mk _ ⟨f (n + 1) x.1, coc x⟩)
    (fun x y ⟨z, hz⟩ => Quot.sound ⟨f n z, by simp only; rw [hfd, hz, map_sub]⟩)
  have equiv : ∀ g c, Hf (HactC g c) = HactD g (Hf c) := by
    intro g c
    induction c using Quot.ind with
    | mk x =>
      rw [sC g x (cocC g x)]
      show Quot.mk _ _ = HactD g (Quot.mk _ ⟨f (n + 1) x.1, coc x⟩)
      rw [sD g _ (cocD g ⟨f (n + 1) x.1, coc x⟩)]
      exact congrArg (Quot.mk _) (Subtype.ext (hfa _ _ _))
  refine ⟨Hf, fun x hx => rfl, equiv, ?_, ?_⟩
  · intro f' Hf' hs hcoc ⟨h, hh⟩ c
    induction c using Quot.ind with
    | mk x =>
      rw [hs x (hcoc x)]
      exact Quot.sound ⟨h n x.1, by simp only; rw [hh, x.2, map_zero, add_zero]⟩
  · intro Hinv hl hr g c
    have inj : Function.Injective Hf := fun a b h => by rw [← hl a, ← hl b, h]
    apply inj
    rw [hr, equiv, hr]

end OMA.P_mo_68839

open OMA.S_mo_68839 OMA.P_mo_68839 in
/-- Cohomology actions and induced maps are defined by Quot.lift (well defined since d commutes with act and f); homotopic maps agree on cocycles; inverse limits are taken componentwise. -/
theorem OMA.solution : type_of% @OMA.S_mo_68839.main := by
  refine ⟨fun C _ d act hC n => p1 C d act hC n,
    fun C D _ _ dC actC dD actD hC hD f hf n HactC HactD sC sD =>
      p2 C D dC actC dD actD hC hD f hf n HactC HactD sC sD, ?_, ?_⟩
  · intro G _ C _ d act hC
    obtain ⟨_, _, _, hda⟩ := hC
    refine ⟨fun n x hx g => by rw [← hda, hx], fun n Hact hs x hx g => ?_⟩
    rw [hs g x (by rw [hx]; exact x.2)]
    exact congrArg (Quot.mk _) (Subtype.ext (hx g))
  · intro G _ C _ d act π hC hπ
    refine ⟨fun n s => ⟨fun k => d k n (s.1 k), fun k => by rw [← (hπ k).1, s.2 k]⟩,
      fun n g s => ⟨fun k => act k n g (s.1 k), fun k => by rw [(hπ k).2, s.2 k]⟩,
      fun n s k => rfl, fun n g s k => rfl, fun n s k => (hC k).1 n (s.1 k), ?_, ?_, ?_, ?_⟩
    · intro n s; exact Subtype.ext (funext fun k => (hC k).2.1 n (s.1 k))
    · intro n g h s; exact Subtype.ext (funext fun k => (hC k).2.2.1 n g h (s.1 k))
    · intro n g s; exact Subtype.ext (funext fun k => (hC k).2.2.2 n g (s.1 k))
    · intro m n Hm hs s hsk g hgs
      exact hs g ⟨s.1 m, hsk m⟩ hgs
