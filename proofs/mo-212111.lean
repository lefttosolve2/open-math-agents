import OMAStatements.S_mo_212111
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.Prod
import Mathlib.Data.Int.Basic

open OMA.S_mo_212111

namespace OMA.P_mo_212111

universe u

def pullbackSubring {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* C) (g : B →+* C) : Subring (A × B) where
  carrier := {p | f p.1 = g p.2}
  zero_mem' := by change f 0 = g 0; simp
  one_mem' := by change f 1 = g 1; simp
  add_mem' := by
    intro a b ha hb
    change f a.1 = g a.2 at ha
    change f b.1 = g b.2 at hb
    change f (a.1 + b.1) = g (a.2 + b.2)
    simp [ha, hb]
  mul_mem' := by
    intro a b ha hb
    change f a.1 = g a.2 at ha
    change f b.1 = g b.2 at hb
    change f (a.1 * b.1) = g (a.2 * b.2)
    simp [ha, hb]
  neg_mem' := by
    intro a ha
    change f a.1 = g a.2 at ha
    change f (-a.1) = g (-a.2)
    simp [ha]

theorem span_surj {A C : Type u} [CommRing A] [CommRing C] {f : A →+* C}
    {M N : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module C N]
    (B : BaseChangeSpan f M N) (hf : Function.Surjective f) :
    Function.Surjective B.toFun := by
  intro n
  obtain ⟨l, rfl⟩ := B.span n
  induction l with
  | nil => exact ⟨0, B.map_zero⟩
  | cons p l ih =>
    obtain ⟨r, hr⟩ := hf p.1
    obtain ⟨x, hx⟩ := ih
    exact ⟨r • p.2 + x, by simp [B.map_add, B.map_smul, hr, hx]⟩

theorem span_zero {A C : Type u} [CommRing A] [CommRing C] {f : A →+* C}
    {M N : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module C N]
    (B : BaseChangeSpan f M N) (h : Subsingleton M) : Subsingleton N := by
  have zero (n : N) : n = 0 := by
    obtain ⟨l, rfl⟩ := B.span n
    induction l with
    | nil => rfl
    | cons p l ih =>
      have hp : p.2 = 0 := h.elim _ _
      simp [hp, B.map_zero, ih]
  exact ⟨fun a b => (zero a).trans (zero b).symm⟩

theorem vanish (T : CofiberHomotopyTriple.{u}) (hT : IsConnective T) (k : ℤ) :
    Subsingleton (T.G₁ k) ∧ Subsingleton (T.G₂ k) ∧ Subsingleton (T.G' k) := by
  obtain ⟨m, hm⟩ := hT
  refine Int.strongRec (m := m) (motive := fun j =>
    Subsingleton (T.G₁ j) ∧ Subsingleton (T.G₂ j) ∧ Subsingleton (T.G' j))
    hm (fun n _ ih => ?_) k
  letI := T.inst₁ n
  letI := T.inst₂ n
  letI := T.inst' n
  have hinj := (T.mv_bij n).1
  have h₂ : Subsingleton (T.G₂ n) := by
    have zero (y : T.G₂ n) : y = 0 := by
      obtain ⟨x, hx⟩ := T.bottom_surj₁ n ih (T.α₁ n 0 - T.α₂ n y)
      have heq : T.α₁ n 0 - T.α₂ n y = T.α₁ n x - T.α₂ n 0 := by
        simpa only [map_zero, sub_zero] using hx.symm
      exact congrArg Prod.snd (hinj (a₁ := (0, y)) (a₂ := (x, 0)) heq)
    exact ⟨fun a b => (zero a).trans (zero b).symm⟩
  have h' := T.bottom_zero₂ n ih h₂
  refine ⟨⟨fun a b => ?_⟩, h₂, h'⟩
  exact congrArg Prod.fst (hinj (a₁ := (a, 0)) (a₂ := (b, 0)) (h'.elim _ _))

def unbounded : CofiberHomotopyTriple.{0} where
  G₁ := fun _ => ℤ
  G₂ := fun _ => ℤ
  G' := fun _ => ℤ × ℤ
  inst₁ := fun _ => inferInstance
  inst₂ := fun _ => inferInstance
  inst' := fun _ => inferInstance
  α₁ := fun _ => AddMonoidHom.inl ℤ ℤ
  α₂ := fun _ => AddMonoidHom.inr ℤ ℤ
  mv_bij := by
    intro k
    change Function.Bijective (fun p : ℤ × ℤ => (p.1, 0) - (0, p.2))
    have form (p : ℤ × ℤ) : (p.1, 0) - (0, p.2) = (p.1, -p.2) := by
      apply Prod.ext
      · change p.1 - 0 = p.1
        simp
      · change (0 : ℤ) - p.2 = -p.2
        simp
    simp only [form]
    refine ⟨fun a b h => ?_, fun b => ⟨(b.1, -b.2), by simp⟩⟩
    have h₁ := congrArg (Prod.fst : ℤ × ℤ → ℤ) h
    have h₂ := congrArg (Prod.snd : ℤ × ℤ → ℤ) h
    exact Prod.ext h₁ (neg_injective h₂)
  bottom_surj₁ := by
    intro n h
    exact False.elim (zero_ne_one ((h (n - 1) (by omega)).1.elim (0 : ℤ) 1))
  bottom_zero₂ := fun _ _ h =>
    False.elim (zero_ne_one (h.elim (0 : ℤ) 1))

end OMA.P_mo_212111

open OMA.P_mo_212111

theorem OMA.solution : type_of% @OMA.S_mo_212111.main := by
  refine ⟨?_, ⟨?_, ?_⟩, vanish, ?_, ?_⟩
  · intro A B C _ _ _ f g hf
    let S := pullbackSubring f g
    let p₁ := (RingHom.fst A B).comp S.subtype
    let p₂ := (RingHom.snd A B).comp S.subtype
    refine ⟨Subring.toCommRing S, p₁, p₂, fun x => x.property, ?_, ?_, ?_⟩
    · intro b
      obtain ⟨a, ha⟩ := hf (g b)
      exact ⟨⟨(a, b), ha⟩, rfl⟩
    · intro a b hab
      refine ⟨⟨(a, b), hab⟩, ⟨rfl, rfl⟩, ?_⟩
      intro x hx
      exact Subtype.ext (Prod.ext hx.1 hx.2)
    · intro c
      obtain ⟨a, ha⟩ := hf c
      exact ⟨a, 0, by simpa using ha⟩
  · intro A C _ _ f M _ _ N _ _ B hf
    exact span_surj B hf
  · intro A C _ _ f M _ _ N _ _ B h
    exact span_zero B h
  · intro C D F R adj
    exact ⟨⟨adj.η, adj.η_iso, adj.η_nat, adj.ε,
      fun Y => adj.ε_iso_of_cofiber_zero Y (vanish _ (adj.cofiber_conn Y)), adj.ε_nat⟩⟩
  · refine ⟨unbounded, fun k => ⟨?_, ?_, ?_⟩⟩
    · change ¬ Subsingleton ℤ
      exact fun h => zero_ne_one (h.elim (0 : ℤ) 1)
    · change ¬ Subsingleton ℤ
      exact fun h => zero_ne_one (h.elim (0 : ℤ) 1)
    · intro h
      exact zero_ne_one (congrArg Prod.fst (h.elim ((0, 0) : ℤ × ℤ) (1, 0)))
