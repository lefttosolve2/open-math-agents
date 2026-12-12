import OMAStatements.S_mo_513076
import Mathlib

/-!
Point-set arguments with predicates as sets. A set closed in an open neighbourhood W
is W intersected with the complement of the open set W minus S. The witnesses use
the discrete two-point chart with three topologies on the product: discrete
(separated), the topology whose opens are closed under passing from (true,false)
to (true,true) (diagonal open, not closed), and the indiscrete one (diagonal not
locally closed).
-/

theorem OMA.solution : type_of% @OMA.S_mo_513076.main := by
  have hloc : ∀ (X : OMA.S_mo_513076.TopSpace) (S W : X.carrier → Prop),
      X.IsOpen W → (∀ x, S x → W x) → X.IsOpen (fun x => W x ∧ ¬ S x) →
      OMA.S_mo_513076.IsLocallyClosed X S := by
    intro X S W hW hSW hWS
    refine ⟨W, fun x => ¬ (W x ∧ ¬ S x), hW, ?_, ?_⟩
    · show X.IsOpen (fun x => ¬ ¬ (W x ∧ ¬ S x))
      have e : (fun x => ¬ ¬ (W x ∧ ¬ S x)) = (fun x => W x ∧ ¬ S x) := by
        funext x
        exact propext not_not
      rw [e]
      exact hWS
    · intro x
      constructor
      · intro hs
        exact ⟨hSW x hs, fun h => h.2 hs⟩
      · rintro ⟨hw, hn⟩
        by_contra hs
        exact hn ⟨hw, hs⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X S
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hS
      exact ⟨fun _ => True, S, X.isOpen_univ, hS, fun x => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩⟩
    · constructor
      · rintro ⟨U, C, hU, hC, h⟩
        refine ⟨U, hU, fun x hx => ((h x).mp hx).1, ?_⟩
        have e : (fun x => U x ∧ ¬ S x) = (fun x => U x ∧ ¬ C x) := by
          funext x
          apply propext
          constructor
          · rintro ⟨hu, hs⟩
            exact ⟨hu, fun hc => hs ((h x).mpr ⟨hu, hc⟩)⟩
          · rintro ⟨hu, hc⟩
            exact ⟨hu, fun hs => hc ((h x).mp hs).2⟩
        rw [e]
        exact X.isOpen_inter U (fun x => ¬ C x) hU hC
      · rintro ⟨W, hW, hSW, hWS⟩
        exact hloc X S W hW hSW hWS
    · intro ι W hW hcov hWS
      refine hloc X S (fun x => ∃ U, (∃ i, U = W i) ∧ U x)
        (X.isOpen_sUnion (fun U => ∃ i, U = W i) ?_) ?_ ?_
      · rintro U ⟨i, rfl⟩
        exact hW i
      · intro x hx
        obtain ⟨i, hi⟩ := hcov x hx
        exact ⟨W i, ⟨i, rfl⟩, hi⟩
      · show X.IsOpen (fun x => (∃ U, (∃ i, U = W i) ∧ U x) ∧ ¬ S x)
        have e : (fun x => (∃ U, (∃ i, U = W i) ∧ U x) ∧ ¬ S x) =
            (fun x => ∃ U, (∃ i, U = fun y => W i y ∧ ¬ S y) ∧ U x) := by
          funext x
          apply propext
          constructor
          · rintro ⟨⟨U, ⟨i, rfl⟩, hx⟩, hs⟩
            exact ⟨fun y => W i y ∧ ¬ S y, ⟨i, rfl⟩, hx, hs⟩
          · rintro ⟨U, ⟨i, rfl⟩, hx, hs⟩
            exact ⟨⟨W i, ⟨i, rfl⟩, hx⟩, hs⟩
        rw [e]
        refine X.isOpen_sUnion (fun U => ∃ i, U = fun y => W i y ∧ ¬ S y) ?_
        rintro U ⟨i, rfl⟩
        exact hWS i
    · rintro Y f T ⟨U, C, hU, hC, h⟩
      exact ⟨fun x => U (f.fn x), fun x => C (f.fn x), f.isOpen_preimage U hU,
        f.isOpen_preimage (fun y => ¬ C y) hC, fun x => h (f.fn x)⟩
  · intro P
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨U, C, hU, hC, h⟩ x
      exact ⟨fun y => U (P.carrier_eq.mpr (x, y)), fun y => C (P.carrier_eq.mpr (x, y)),
        P.slice_open x U hU, P.slice_open x (fun p => ¬ C p) hC,
        fun y => h (P.carrier_eq.mpr (x, y))⟩
    · rintro ⟨U, C, hU, hC, h⟩ T fg
      exact ⟨fun x => U (fg.fn x), fun x => C (fg.fn x), fg.isOpen_preimage U hU,
        fg.isOpen_preimage (fun y => ¬ C y) hC, fun x => h (fg.fn x)⟩
    · intro W C _ hC h hCW
      show P.UxU.IsOpen (fun p => ¬ P.rel p)
      have e : (fun p => ¬ P.rel p) = (fun p => ¬ C p) := by
        funext p
        apply propext
        constructor
        · intro hn hc
          exact hn ((h p).mpr ⟨hCW p hc, hc⟩)
        · intro hn hr
          exact hn ((h p).mp hr).2
      rw [e]
      exact hC
  · refine ⟨{
      U := { carrier := Bool, IsOpen := fun _ => True, isOpen_univ := trivial,
             isOpen_empty := trivial, isOpen_inter := fun _ _ _ _ => trivial,
             isOpen_sUnion := fun _ _ => trivial }
      UxU := { carrier := Bool × Bool, IsOpen := fun _ => True, isOpen_univ := trivial,
               isOpen_empty := trivial, isOpen_inter := fun _ _ _ _ => trivial,
               isOpen_sUnion := fun _ _ => trivial }
      carrier_eq := rfl
      rel := fun p : Bool × Bool => p.1 = p.2
      rel_refl := fun _ => rfl
      rel_symm := fun _ _ h => h.symm
      rel_trans := fun _ _ _ h1 h2 => h1.trans h2
      slice_open := fun _ _ _ => trivial }, ?_, ?_, ?_⟩
    · exact True.intro
    · exact ⟨fun _ => True, fun p : Bool × Bool => p.1 = p.2, True.intro, True.intro,
        fun p => ⟨fun h => ⟨True.intro, h⟩, fun h => h.2⟩⟩
    · refine ⟨true, false, ?_, ?_⟩
      · intro h
        exact absurd (show true = false from h) (by decide)
      · intro h
        exact absurd (show true = false from h) (by decide)
  · refine ⟨{
      U := { carrier := Bool, IsOpen := fun _ => True, isOpen_univ := trivial,
             isOpen_empty := trivial, isOpen_inter := fun _ _ _ _ => trivial,
             isOpen_sUnion := fun _ _ => trivial }
      UxU := { carrier := Bool × Bool
               IsOpen := fun W => W (true, false) → W (true, true)
               isOpen_univ := fun _ => trivial
               isOpen_empty := fun h => h
               isOpen_inter := fun _ _ hU hV h => ⟨hU h.1, hV h.2⟩
               isOpen_sUnion := fun _ hF h => ⟨h.choose, h.choose_spec.1,
                 hF h.choose h.choose_spec.1 h.choose_spec.2⟩ }
      carrier_eq := rfl
      rel := fun p : Bool × Bool => p.1 = p.2
      rel_refl := fun _ => rfl
      rel_symm := fun _ _ h => h.symm
      rel_trans := fun _ _ _ h1 h2 => h1.trans h2
      slice_open := fun _ _ _ => trivial }, ?_, ?_⟩
    · exact ⟨fun p : Bool × Bool => p.1 = p.2, fun _ => True, fun _ => rfl, fun h => h,
        fun p => ⟨fun h => ⟨h, True.intro⟩, fun h => h.1⟩⟩
    · intro h
      have h' : (¬ (true = false)) → ¬ (true = true) := h
      exact h' (by decide) rfl
  · refine ⟨{
      U := { carrier := Bool, IsOpen := fun _ => True, isOpen_univ := trivial,
             isOpen_empty := trivial, isOpen_inter := fun _ _ _ _ => trivial,
             isOpen_sUnion := fun _ _ => trivial }
      UxU := { carrier := Bool × Bool
               IsOpen := fun W => (∀ p, W p) ∨ (∀ p, ¬ W p)
               isOpen_univ := Or.inl fun _ => trivial
               isOpen_empty := Or.inr fun _ h => h
               isOpen_inter := fun _ _ hU hV =>
                 hU.elim (fun a => hV.elim (fun b => Or.inl fun p => ⟨a p, b p⟩)
                   (fun b => Or.inr fun p h => b p h.2)) (fun a => Or.inr fun p h => a p h.1)
               isOpen_sUnion := fun F hF =>
                 Classical.byCases (p := ∃ U, F U ∧ ∀ p, U p)
                   (fun ex => Or.inl fun p => ⟨ex.choose, ex.choose_spec.1, ex.choose_spec.2 p⟩)
                   (fun ex => Or.inr fun p hp =>
                     (hF hp.choose hp.choose_spec.1).elim
                       (fun a => ex ⟨hp.choose, hp.choose_spec.1, a⟩)
                       (fun b => b p hp.choose_spec.2)) }
      carrier_eq := rfl
      rel := fun p : Bool × Bool => p.1 = p.2
      rel_refl := fun _ => rfl
      rel_symm := fun (x y : Bool) (h : x = y) => (h.symm : y = x)
      rel_trans := fun (x y z : Bool) (h1 : x = y) (h2 : y = z) => (h1.trans h2 : x = z)
      slice_open := fun _ _ _ => trivial }, ?_⟩
    rintro ⟨U, C, hU, hC, h⟩
    have h1 : U (true, true) ∧ C (true, true) := (h (true, true)).mp rfl
    have hU' : (∀ p, U p) ∨ (∀ p, ¬ U p) := hU
    have hC' : (∀ p, ¬ C p) ∨ (∀ p, ¬ ¬ C p) := hC
    rcases hU' with hU1 | hU1
    · rcases hC' with hC1 | hC1
      · exact hC1 _ h1.2
      · have h2 : true = false := (h (true, false)).mpr ⟨hU1 _, not_not.mp (hC1 _)⟩
        exact absurd h2 (by decide)
    · exact hU1 _ h1.1
