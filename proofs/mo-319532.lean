import OMAStatements.S_mo_319532
import Mathlib

/-!
Parts 1 to 3 are diagram chases using the exactness axioms of the diagram (after
deriving that an additive map preserves zero and subtraction).  For part 4 take
`H2Z = Hhat2 = ℤ × ZMod 2`, `H2R = Ω2cl = ℤ`, `Flat = ZMod 2`, trivial gauge torus,
`realMap (a, t) = 2 a`, `curv (a, t) = 2 a`, `c1 = id`, `inclFlat t = (0, t)`.
-/

open OMA.S_mo_319532 in
theorem OMA.solution : type_of% @OMA.S_mo_319532.main := by
  have hz : ∀ {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : AddHom' A B),
      f.toFun 0 = 0 := by
    intro A B _ _ f
    have h := f.map_add 0 0
    rw [add_zero] at h
    exact add_left_cancel (a := f.toFun 0) (by rw [add_zero, ← h])
  have hsub : ∀ {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : AddHom' A B) (x y : A),
      f.toFun (x - y) = f.toFun x - f.toFun y := by
    intro A B _ _ f x y
    have h := f.map_add (x - y) y
    rw [sub_add_cancel] at h
    rw [h, add_sub_cancel_right]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H2Z H2R Ω Hh Fl GT _ _ _ _ _ _ D ω
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨D.c1.toFun x, (D.chern_weil x).symm⟩
    · rintro ⟨c, hc⟩
      obtain ⟨x, hx, -⟩ := D.weil_kostant ω c hc.symm
      exact ⟨x, hx⟩
  · intro H2Z H2R Ω Hh Fl GT _ _ _ _ _ _ D
    constructor
    · constructor
      · intro hinj f
        apply hinj
        rw [hz D.realMap]
        exact (D.exact_bock_real _).mpr ⟨f, rfl⟩
      · intro hb c1 c2 h
        have h0 : D.realMap.toFun (c1 - c2) = 0 := by rw [hsub, h, sub_self]
        obtain ⟨f, hf⟩ := (D.exact_bock_real _).mp h0
        rw [hb f] at hf
        exact sub_eq_zero.mp hf.symm
    · intro x0 c
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [← hx]
        exact (D.chern_weil x).symm
      · intro h
        exact D.weil_kostant _ c h.symm
  · intro H2Z H2R Ω Hh Fl GT _ _ _ _ _ _ D x0
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro f1 f2 h
      exact D.inclFlat_inj _ _ (add_left_cancel h)
    · intro x
      constructor
      · intro h
        have h0 : D.curv.toFun (x - x0) = 0 := by rw [hsub, h, sub_self]
        obtain ⟨f, hf⟩ := (D.exact_flat_curv _).mp h0
        exact ⟨f, by rw [hf, add_sub_cancel]⟩
      · rintro ⟨f, rfl⟩
        rw [D.curv.map_add, (D.exact_flat_curv _).mpr ⟨f, rfl⟩, add_zero]
    · intro t1 t2 h
      exact D.inclTorus_inj _ _ (D.inclFlat_inj _ _ (add_left_cancel h))
    · intro x
      constructor
      · rintro ⟨h1, h2⟩
        have h0 : D.curv.toFun (x - x0) = 0 := by rw [hsub, h1, sub_self]
        obtain ⟨f, hf⟩ := (D.exact_flat_curv _).mp h0
        have hb : D.bockstein.toFun f = 0 := by
          rw [← D.c1_inclFlat, hf, hsub, h2, sub_self]
        obtain ⟨t, ht⟩ := (D.exact_torus_bock f).mp hb
        exact ⟨t, by rw [ht, hf, add_sub_cancel]⟩
      · rintro ⟨t, rfl⟩
        constructor
        · rw [D.curv.map_add, (D.exact_flat_curv _).mpr ⟨_, rfl⟩, add_zero]
        · rw [D.c1.map_add, D.c1_inclFlat, (D.exact_torus_bock _).mpr ⟨t, rfl⟩, add_zero]
  · refine ⟨ℤ × ZMod 2, ℤ, ℤ, ℤ × ZMod 2, ZMod 2, Unit, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance,
      { realMap := ⟨fun c => 2 * c.1, fun x y => by rw [Prod.fst_add, mul_add]⟩
        deRham := ⟨fun w => w, fun _ _ => rfl⟩
        curv := ⟨fun x => 2 * x.1, fun x y => by rw [Prod.fst_add, mul_add]⟩
        c1 := ⟨fun x => x, fun _ _ => rfl⟩
        inclFlat := ⟨fun f => (0, f), fun x y => by rw [Prod.mk_add_mk, add_zero]⟩
        bockstein := ⟨fun f => (0, f), fun x y => by rw [Prod.mk_add_mk, add_zero]⟩
        inclTorus := ⟨fun _ => 0, fun _ _ => (add_zero _).symm⟩
        chern_weil := fun x => rfl
        weil_kostant := fun ω c h => ⟨c, h.symm, rfl⟩
        c1_inclFlat := fun f => rfl
        inclFlat_inj := fun f1 f2 h => congrArg Prod.snd h
        exact_flat_curv := fun x =>
          ⟨fun h => ⟨x.2, Prod.ext (show (0 : ℤ) = x.1 by
              have h' : 2 * x.1 = 0 := h
              omega) rfl⟩,
            by
              rintro ⟨f, rfl⟩
              exact mul_zero 2⟩
        inclTorus_inj := fun _ _ _ => rfl
        exact_torus_bock := fun f =>
          ⟨fun h => ⟨(), (congrArg Prod.snd h).symm⟩,
            by
              rintro ⟨t, rfl⟩
              rfl⟩
        exact_bock_real := fun c =>
          ⟨fun h => ⟨c.2, Prod.ext (show (0 : ℤ) = c.1 by
              have h' : 2 * c.1 = 0 := h
              omega) rfl⟩,
            by
              rintro ⟨f, rfl⟩
              exact mul_zero 2⟩ },
      1, 2, (1, 0), (1, 1), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      have h1 : ((0 : ℤ), (0 : ZMod 2)) = (0, 1) := h (0, 0) (0, 1) rfl
      exact absurd (congrArg Prod.snd h1) (by decide)
    · rintro ⟨x, hx⟩
      have h' : 2 * x.1 = 1 := hx
      omega
    · rfl
    · rfl
    · intro h
      exact absurd (congrArg Prod.snd h) (by decide)
    · intro h
      exact absurd (congrArg Prod.snd h) (by decide)
