import OMAStatements.S_mo_141670
import Mathlib

-- Problem: mo-141670
-- Upstream: https://mathoverflow.net/questions/141670
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_141670

open OMA.S_mo_141670

variable {n : ℕ}

abbrev regularData (R : Type) [Ring R] (h : Nat.card R = n) : Data n where
  A := R
  group := inferInstance
  size := h
  point := 1
  ops := Set.range AddMonoid.End.mulRight

def regularHom (R : Type) [Ring R] (h : Nat.card R = n) : R →+* C (regularData R h) where
  toFun a := ⟨AddMonoid.End.mulLeft a, Subring.mem_centralizer_iff.mpr (by
    rintro _ ⟨b, rfl⟩
    ext x
    change (a * x) * b = a * (x * b)
    exact mul_assoc a x b)⟩
  map_zero' := by
    apply Subtype.ext
    exact map_zero AddMonoid.End.mulLeft
  map_add' a b := by
    apply Subtype.ext
    exact map_add AddMonoid.End.mulLeft a b
  map_one' := by
    apply Subtype.ext
    ext x
    exact one_mul x
  map_mul' a b := by
    apply Subtype.ext
    ext x
    exact mul_assoc a b x

theorem regularHom_ev (R : Type) [Ring R] (h : Nat.card R = n) (a : R) :
    ev (regularData R h) (regularHom R h a) = a :=
  mul_one a

theorem regularHom_surjective (R : Type) [Ring R] (h : Nat.card R = n) :
    Function.Surjective (regularHom R h) := by
  intro f
  refine ⟨f.val (1 : R), ?_⟩
  apply Subtype.ext
  ext x
  have hc := Subring.mem_centralizer_iff.mp f.property
    (AddMonoid.End.mulRight x) ⟨x, rfl⟩
  have hx : f.val (1 : R) * x = f.val ((1 : R) * x) :=
    DFunLike.congr_fun hc (1 : R)
  change f.val (1 : R) * x = f.val x
  simpa only [one_mul] using hx

theorem regularHom_bijective (R : Type) [Ring R] (h : Nat.card R = n) :
    Function.Bijective (regularHom R h) :=
  ⟨fun a b hab => by
    calc
      a = ev (regularData R h) (regularHom R h a) := (regularHom_ev R h a).symm
      _ = ev (regularData R h) (regularHom R h b) := congrArg _ hab
      _ = b := regularHom_ev R h b,
    regularHom_surjective R h⟩

theorem regular_ev_bijective (R : Type) [Ring R] (h : Nat.card R = n) :
    Function.Bijective (ev (regularData R h)) := by
  constructor
  · intro f g
    obtain ⟨a, rfl⟩ := regularHom_surjective R h f
    obtain ⟨b, rfl⟩ := regularHom_surjective R h g
    intro hab
    rw [regularHom_ev, regularHom_ev] at hab
    rw [hab]
  · exact fun a => ⟨regularHom R h a, regularHom_ev R h a⟩

theorem ev_mul (d : Data n) (f g : C d) :
    ev d (f * g) = f.val (ev d g) := rfl

theorem unit_iff_bijective (d : Data n) (h : Function.Bijective (ev d)) (f : C d) :
    IsUnit f ↔ Function.Bijective f.val := by
  let e : C d ≃ d.A := Equiv.ofBijective (ev d) h
  have hc : (ev d) ∘ (f * ·) = f.val ∘ (ev d) := funext (ev_mul d f)
  rw [IsUnit.isUnit_iff_mulLeft_bijective]
  constructor
  · intro hf
    have hh := (h.comp hf).comp e.symm.bijective
    convert hh using 1
    funext x
    change f.val x = ((ev d ∘ (f * ·)) (e.symm x))
    rw [hc]
    exact (congrArg (fun y => f.val y) (e.apply_symm_apply x)).symm
  · intro hf
    have hh := e.symm.bijective.comp (hf.comp h)
    convert hh using 1
    funext x
    change f * x = e.symm ((f.val ∘ ev d) x)
    rw [← hc]
    exact (e.symm_apply_apply (f * x)).symm

theorem complement_apply (d : Data n) (f : C d) (x : d.A) :
    (1 - f).val x = x - f.val x := rfl

theorem noncomm_iff (d : Data n) :
    (∃ f g : C d, ∃ x : d.A, f.val (g.val x) ≠ g.val (f.val x)) ↔
      ∃ f g : C d, f * g ≠ g * f := by
  constructor
  · rintro ⟨f, g, x, hx⟩
    exact ⟨f, g, fun h => hx (congrArg (fun a : C d => a.val x) h)⟩
  · rintro ⟨f, g, h⟩
    classical
    refine ⟨f, g, ?_⟩
    by_contra hn
    push Not at hn
    apply h
    apply Subtype.ext
    exact AddMonoidHom.ext hn

theorem local_units (R : Type) [Ring R] [IsLocalRing R] (a : R) :
    IsUnit a ∨ IsUnit (1 - a) :=
  IsLocalRing.isUnit_or_isUnit_of_isUnit_add (by rw [add_sub_cancel]; exact isUnit_one)

theorem target_iff (R : Type) [Ring R] :
    Target n R ↔ ∃ d : Data n, Good d ∧ Nonempty (R ≃+* C d) := by
  constructor
  · rintro ⟨hs, hl, a, b, hab⟩
    let : IsLocalRing R := hl
    let d := regularData R hs
    let e : R ≃+* C d := RingEquiv.ofBijective (regularHom R hs) (regularHom_bijective R hs)
    have he := regular_ev_bijective R hs
    refine ⟨d, ⟨he, (noncomm_iff d).2 ⟨e a, e b, ?_⟩, ?_⟩, ⟨e⟩⟩
    · intro h
      apply hab
      exact e.injective (by simpa only [map_mul] using h)
    · intro f
      obtain ⟨a, rfl⟩ := e.surjective f
      rcases local_units R a with hu | hu
      · exact Or.inl ((unit_iff_bijective d he _).1 (hu.map e))
      · have hv : IsUnit (1 - e a) := by simpa only [map_sub, map_one] using hu.map e
        exact Or.inr ((unit_iff_bijective d he _).1 hv)
  · rintro ⟨d, ⟨he, hn, hu⟩, ⟨e⟩⟩
    obtain ⟨f, g, hfg⟩ := (noncomm_iff d).1 hn
    have hnoncomm : e.symm f * e.symm g ≠ e.symm g * e.symm f := by
      intro h
      apply hfg
      exact e.symm.injective (by simpa only [map_mul] using h)
    have : Nontrivial R := ⟨⟨_, _, hnoncomm⟩⟩
    refine ⟨(Nat.card_congr (e.toEquiv.trans (Equiv.ofBijective (ev d) he))).trans d.size,
      IsLocalRing.of_isUnit_or_isUnit_one_sub_self ?_, e.symm f, e.symm g, hnoncomm⟩
    intro a
    rcases hu (e a) with hb | hb
    · exact Or.inl ((MulEquiv.isUnit_map e).mp ((unit_iff_bijective d he _).2 hb))
    · apply Or.inr
      apply (MulEquiv.isUnit_map e).mp
      rw [map_sub, map_one]
      exact (unit_iff_bijective d he _).2 hb

theorem conjugate_iff (d e : Data n) (hd : Good d) (he : Good e) :
    Nonempty (C d ≃+* C e) ↔ Conjugate d e := by
  let ed := AddEquiv.ofBijective (ev d) hd.1
  let ee := AddEquiv.ofBijective (ev e) he.1
  constructor
  · rintro ⟨i⟩
    let u := (ed.symm.trans i.toAddEquiv).trans ee
    have hu (f : C d) : u (ev d f) = ev e (i f) := by
      change ee (i (ed.symm (ed f))) = ee (i f)
      rw [ed.symm_apply_apply]
    refine ⟨u, ?_, fun f => ⟨i f, ?_⟩⟩
    · have h := hu (1 : C d)
      rw [show i (1 : C d) = 1 from map_one i] at h
      exact h
    · intro x
      obtain ⟨g, rfl⟩ := hd.1.surjective x
      rw [← ev_mul, hu, hu, map_mul, ev_mul]
  · rintro ⟨u, hp, hi⟩
    let i := (ed.trans u).trans ee.symm
    have hi_ev (f : C d) : ev e (i f) = u (ev d f) := ee.apply_symm_apply _
    have hi_apply (f : C d) (x : d.A) : u (f.val x) = (i f).val (u x) := by
      obtain ⟨g, hg⟩ := hi f
      have hgi : g = i f := he.1.injective (by
        rw [hi_ev]
        change g.val e.point = u (f.val d.point)
        rw [← hp]
        exact (hg d.point).symm)
      rw [← hgi]
      exact hg x
    refine ⟨{ i with map_mul' := ?_ }⟩
    intro f g
    apply he.1.injective
    change ev e (i (f * g)) = ev e (i f * i g)
    rw [hi_ev, ev_mul, ev_mul, hi_ev, hi_apply]

end OMA.Aux_mo_141670

theorem OMA.solution : type_of% @OMA.S_mo_141670.main := by
  intro n _
  exact ⟨OMA.Aux_mo_141670.target_iff, OMA.Aux_mo_141670.conjugate_iff⟩
