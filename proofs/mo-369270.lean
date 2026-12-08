import OMAStatements.S_mo_369270
import Mathlib

/-!
Adjoining one isolated point per target element gives the first factorization.
Factoring through the image gives the second. Its diagonal is determined on
the surjective image, and order reflection makes it monotone.
-/

open CategoryTheory CategoryTheory.MorphismProperty OMA.S_mo_369270 in
theorem OMA.solution : type_of% @OMA.S_mo_369270.main := by
  classical
  have stableS : surjections.IsStableUnderRetracts := by
    constructor
    intro X Y Z W f g h hg y
    obtain ⟨z, hz⟩ := hg (h.i.right y)
    refine ⟨h.r.left z, ?_⟩
    calc
      f (h.r.left z) = h.r.right (g z) := congrArg (fun (k : Z ⟶ Y) => k z) h.r_w
      _ = h.r.right (h.i.right y) := congrArg _ hz
      _ = y := congrArg (fun (k : Y ⟶ Y) => k y) h.retract_right
  have stableE : orderEmbeddings.IsStableUnderRetracts := by
    constructor
    intro X Y Z W f g h hg x y hxy
    have comm (a : X) : g (h.i.left a) = h.i.right (f a) :=
      congrArg (fun (k : X ⟶ W) => k a) h.i_w
    have ret (a : X) : h.r.left (h.i.left a) = a :=
      congrArg (fun (k : X ⟶ X) => k a) h.retract_left
    have hl : g (h.i.left x) ≤ g (h.i.left y) := by
      rw [comm, comm]
      exact h.i.right.hom.monotone hxy
    simpa only [ret] using h.r.left.hom.monotone (hg hl)
  have fac₁ : HasFactorization surjections.llp surjections := by
    constructor
    intro A B f
    let _ : PartialOrder (Discrete B) :=
      { le := Eq, le_refl := Eq.refl, le_trans := fun _ _ _ => Eq.trans,
        le_antisymm := fun _ _ h _ => h }
    let Z := PartOrd.of (A ⊕ Discrete B)
    let i : A ⟶ Z := PartOrd.ofHom ⟨Sum.inl, Sum.inl_mono⟩
    let extend {T : PartOrd} (u : A ⟶ T) (v : B → T) : Z ⟶ T :=
      PartOrd.ofHom ⟨Sum.elim u (fun b => v b.as), by
        intro a b hab
        cases hab with
        | inl h => exact u.hom.monotone h
        | inr h => cases h; exact le_rfl⟩
    let p : Z ⟶ B := extend f id
    refine ⟨⟨Z, i, p, PartOrd.ext (fun _ => rfl), ?_, fun y => ⟨Sum.inr ⟨y⟩, rfl⟩⟩⟩
    intro X Y m hm
    constructor
    intro u v sq
    let lift := extend u (fun b => (hm (v (Sum.inr ⟨b⟩))).choose)
    apply CommSq.HasLift.mk'
    refine ⟨lift, PartOrd.ext (fun _ => rfl), PartOrd.ext ?_⟩
    rintro (a | b)
    · exact congrArg (fun (t : A ⟶ Y) => t a) sq.w
    · exact (hm (v (Sum.inr b))).choose_spec
  have fac₂ : HasFactorization surjections orderEmbeddings := by
    constructor
    intro A B f
    let Z := PartOrd.of (Set.range f)
    let i : A ⟶ Z := PartOrd.ofHom ⟨fun a => ⟨f a, a, rfl⟩, fun _ _ h => f.hom.monotone h⟩
    let p : Z ⟶ B := PartOrd.ofHom ⟨Subtype.val, fun _ _ h => h⟩
    refine ⟨⟨Z, i, p, PartOrd.ext (fun _ => rfl), ?_, fun ⦃_ _⦄ h => h⟩⟩
    rintro ⟨_, a, rfl⟩
    exact ⟨a, rfl⟩
  have diag {A B X Y : PartOrd} {e : A ⟶ B} {m : X ⟶ Y}
      (he : surjections e) (hm : orderEmbeddings m) {f : A ⟶ X} {g : B ⟶ Y}
      (sq : CommSq f e m g) : ∃! d : B ⟶ X, e ≫ d = f ∧ d ≫ m = g := by
    let d (b : B) := f (he b).choose
    have comm (a : A) : m (f a) = g (e a) := congrArg (fun (t : A ⟶ Y) => t a) sq.w
    have hd (b : B) : m (d b) = g b := (comm _).trans (congrArg g (he b).choose_spec)
    have inj : Function.Injective m := fun _ _ h => le_antisymm (hm h.le) (hm h.ge)
    let l : B ⟶ X := PartOrd.ofHom ⟨d, fun a b h => hm (by rw [hd, hd]; exact g.hom.monotone h)⟩
    refine ⟨l, ⟨PartOrd.ext (fun a => inj ((hd _).trans (comm a).symm)), PartOrd.ext hd⟩, ?_⟩
    intro t ht
    exact PartOrd.ext fun b => inj ((congrArg (fun (k : B ⟶ Y) => k b) ht.2).trans (hd b).symm)
  refine ⟨IsWeakFactorizationSystem.mk' _ _ (fun _ p hi hp => hi p hp), ?_, @diag⟩
  apply IsWeakFactorizationSystem.mk'
  intro A B X Y e m he hm
  constructor
  intro f g sq
  obtain ⟨d, hd, _⟩ := diag he hm sq
  exact CommSq.HasLift.mk' ⟨d, hd.1, hd.2⟩
