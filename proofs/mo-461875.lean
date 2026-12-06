import OMAStatements.S_mo_461875

-- Counterexample to finite linear representability (MathOverflow 461875).
-- Credit: @apullin
--
-- We use a gluing along an edge of two subspace lattices in different
-- characteristics. For the classical mixed-characteristic gluing idea, see
-- Day and Freese, The Role of Gluing Constructions in Modular Lattice Theory:
-- https://math.hawaii.edu/~ralph/Preprints/DayFreese-Gluing.pdf
--
-- Full sequence powers supply a common infinite model. In any finite model,
-- a class at the upper end of the shared edge, modulo the lower relation,
-- would be both even (characteristic two) and odd (characteristic three).

open OMA.S_mo_461875

namespace Mo461875

/-- Commuting equivalences have a join witnessed by a path of length two. -/
theorem sup_iff_comp {X : Type} {s t : Setoid X} (h : Commutes s t) (x z : X) :
    (s ⊔ t).r x z ↔ ∃ y, s.r x y ∧ t.r y z := by
  let u : Setoid X := ⟨fun a c => ∃ b, s.r a b ∧ t.r b c, by
    constructor
    · intro a
      exact ⟨a, s.refl' a, t.refl' a⟩
    · rintro a c ⟨b, hab, hbc⟩
      obtain ⟨d, had, hdc⟩ := h a b c hab hbc
      exact ⟨d, s.symm' hdc, t.symm' had⟩
    · rintro a c e ⟨b, hab, hbc⟩ ⟨d, hcd, hde⟩
      obtain ⟨f, hdf, hfb⟩ := h d c b (s.symm' hcd) (t.symm' hbc)
      exact ⟨f, s.trans' hab (s.symm' hfb), t.trans' (t.symm' hdf) hde⟩⟩
  have hu : s ⊔ t ≤ u := sup_le (fun {_ b} hab => ⟨b, hab, t.refl' b⟩)
    (fun {a _} hab => ⟨a, s.refl' a, hab⟩)
  exact ⟨fun h' => hu h', fun ⟨y, hxy, hyz⟩ =>
    (s ⊔ t).trans' ((le_sup_left : s ≤ s ⊔ t) hxy) ((le_sup_right : t ≤ s ⊔ t) hyz)⟩

/-- For a family preserving meet and representing join by composition,
commutation and preservation of the partition lattice join follow. -/
theorem linearRep_of_comp {L X : Type} [Lattice L] (p : L → Setoid X)
    (hinj : Function.Injective p)
    (hinf : ∀ a b x z, (p (a ⊓ b)).r x z ↔ (p a).r x z ∧ (p b).r x z)
    (hsup : ∀ a b x z, (p (a ⊔ b)).r x z ↔ ∃ y, (p a).r x y ∧ (p b).r y z) :
    IsLinearRep p := by
  have hc : ∀ a b, Commutes (p a) (p b) := by
    intro a b x y z hxy hyz
    apply (hsup b a x z).mp
    rw [sup_comm b a]
    exact (hsup a b x z).mpr ⟨y, hxy, hyz⟩
  exact ⟨hinj, fun a b => Setoid.ext fun x z =>
    (hsup a b x z).trans (sup_iff_comp (hc a b) x z).symm,
    fun a b => Setoid.ext (hinf a b), hc⟩

/-- On any sublattice of additive subgroups, cosets give a linear representation. -/
def cosetSetoid {G : Type} [AddCommGroup G] (U : AddSubgroup G) : Setoid G where
  r x y := y - x ∈ U
  iseqv := by
    constructor
    · intro x
      simp
    · intro x y h
      change y - x ∈ U at h
      simpa only [neg_sub] using U.neg_mem h
    · intro x y z h₁ h₂
      change y - x ∈ U at h₁
      change z - y ∈ U at h₂
      simpa only [sub_add_sub_cancel] using U.add_mem h₂ h₁

theorem linearRep_of_addSubgroup {L G : Type} [Lattice L] [AddCommGroup G]
    (q : LatticeHom L (AddSubgroup G))
    (hq : Function.Injective q) : IsLinearRep (fun a => cosetSetoid (q a)) := by
  apply linearRep_of_comp
  · intro a b h
    apply hq
    ext x
    change cosetSetoid (q a) = cosetSetoid (q b) at h
    have hh : (cosetSetoid (q a)).r 0 x ↔ (cosetSetoid (q b)).r 0 x := by rw [h]
    change x - 0 ∈ q a ↔ x - 0 ∈ q b at hh
    simpa only [sub_zero] using hh
  · intro a b x z
    change z - x ∈ q (a ⊓ b) ↔ _
    rw [map_inf]
    rfl
  · intro a b x z
    change z - x ∈ q (a ⊔ b) ↔ ∃ y, y - x ∈ q a ∧ z - y ∈ q b
    rw [map_sup, AddSubgroup.mem_sup]
    constructor
    · rintro ⟨u, hu, v, hv, huv⟩
      refine ⟨u + x, ?_, ?_⟩
      · simpa using hu
      · have he : z - (u + x) = v := by
          calc
            z - (u + x) = (z - x) - u := by abel
            _ = v := by rw [← huv]; abel
        rwa [he]
    · rintro ⟨y, hy, hz⟩
      exact ⟨y - x, hy, z - y, hz, by abel⟩

end Mo461875

open OMA.S_mo_461875

namespace Mo461875

structure Rep (L X : Type) [Lattice L] where
  F : LatticeHom L (Setoid X)
  commute : ∀ a b, Commutes (F a) (F b)

namespace Rep

variable {L X Y : Type} [Lattice L]

theorem mono (p : Rep L X) : Monotone p.F := OrderHomClass.monotone p.F

theorem sup_rel (p : Rep L X) (a b : L) (x z : X) :
    (p.F (a ⊔ b)).r x z ↔ ∃ y, (p.F a).r x y ∧ (p.F b).r y z := by
  rw [map_sup]
  exact sup_iff_comp (p.commute a b) x z

theorem inf_rel (p : Rep L X) (a b : L) (x z : X) :
    (p.F (a ⊓ b)).r x z ↔ (p.F a).r x z ∧ (p.F b).r x z := by
  rw [map_inf]
  rfl

def ofComp (f : L → Setoid X)
    (hi : ∀ a b x z, (f (a ⊓ b)).r x z ↔ (f a).r x z ∧ (f b).r x z)
    (hs : ∀ a b x z, (f (a ⊔ b)).r x z ↔ ∃ y, (f a).r x y ∧ (f b).r y z) :
    Rep L X :=
  have hc : ∀ a b, Commutes (f a) (f b) := by
    intro a b x y z hxy hyz
    apply (hs b a x z).mp
    rw [sup_comm b a]
    exact (hs a b x z).mpr ⟨y, hxy, hyz⟩
  ⟨{ toFun := f
     map_sup' := fun a b => Setoid.ext fun x z =>
       (hs a b x z).trans (sup_iff_comp (hc a b) x z).symm
     map_inf' := fun a b => Setoid.ext (hi a b) }, hc⟩

def ofLinear {f : L → Setoid X} (h : IsLinearRep f) : Rep L X :=
  ⟨{ toFun := f, map_sup' := h.2.1, map_inf' := h.2.2.1 }, h.2.2.2⟩

theorem isLinear (p : Rep L X) (h : Function.Injective p.F) : IsLinearRep p.F :=
  ⟨h, map_sup p.F, map_inf p.F, p.commute⟩

def comp {M : Type} [Lattice M] (p : Rep L X) (f : LatticeHom M L) : Rep M X :=
  ⟨p.F.comp f, fun a b => p.commute (f a) (f b)⟩

def pull (p : Rep L X) (f : Y → X) (hf : Function.Surjective f) : Rep L Y :=
  ofComp (fun a => (p.F a).comap f)
    (fun a b x z => p.inf_rel a b (f x) (f z))
    (fun a b x z => (p.sup_rel a b (f x) (f z)).trans
      ⟨fun ⟨y, h₁, h₂⟩ => by
        obtain ⟨y', rfl⟩ := hf y
        exact ⟨y', h₁, h₂⟩, fun ⟨y, h₁, h₂⟩ => ⟨f y, h₁, h₂⟩⟩)

def withEq (p : Rep L X) (Y : Type) : Rep L (X × Y) := by
  refine ofComp (fun a => (p.F a).prod ⊥) ?_ ?_
  · intro a b x z
    change ((p.F (a ⊓ b)).r x.1 z.1 ∧ x.2 = z.2) ↔ _
    rw [p.inf_rel]
    change (_ ∧ _) ∧ _ ↔ (_ ∧ _) ∧ (_ ∧ _)
    tauto
  · intro a b x z
    change ((p.F (a ⊔ b)).r x.1 z.1 ∧ x.2 = z.2) ↔ _
    rw [p.sup_rel]
    constructor
    · rintro ⟨⟨y, hxy, hyz⟩, he⟩
      exact ⟨(y, x.2), ⟨hxy, rfl⟩, ⟨hyz, he⟩⟩
    · rintro ⟨y, ⟨hxy, h₁⟩, ⟨hyz, h₂⟩⟩
      exact ⟨⟨y.1, hxy, hyz⟩, h₁.trans h₂⟩

abbrev Class (r : Setoid X) (x : X) := {y : X // r.r x y}

instance {r : Setoid X} {x : X} [Finite X] : Finite (Class r x) :=
  Finite.of_injective (fun y => y.1) Subtype.val_injective

variable [BoundedOrder L]

def restrict (p : Rep L X) (x : X) : Rep L (Class (p.F ⊤) x) := by
  refine ofComp (fun a => (p.F a).comap Subtype.val) ?_ ?_
  · intro a b y z
    exact p.inf_rel a b y.1 z.1
  · intro a b y z
    exact (p.sup_rel a b y.1 z.1).trans
      ⟨fun ⟨w, h₁, h₂⟩ =>
        ⟨⟨w, (p.F ⊤).trans' y.2 (p.mono le_top h₁)⟩, h₁, h₂⟩,
        fun ⟨w, h₁, h₂⟩ => ⟨w.1, h₁, h₂⟩⟩

theorem restrict_top (p : Rep L X) (x : X) : (p.restrict x).F ⊤ = ⊤ :=
  Setoid.eq_top_iff.mpr fun y z => (p.F ⊤).trans' ((p.F ⊤).symm' y.2) z.2

def collapse (p : Rep L X) : Rep L (Quotient (p.F ⊥)) := by
  let f (a : L) := Setoid.correspondence (p.F ⊥) ⟨p.F a, p.mono bot_le⟩
  refine ofComp f ?_ ?_
  · intro a b
    apply Quotient.ind₂
    exact p.inf_rel a b
  · intro a b
    apply Quotient.ind₂
    intro x z
    exact (p.sup_rel a b x z).trans
      ⟨fun ⟨y, h₁, h₂⟩ => ⟨Quotient.mk _ y, h₁, h₂⟩, fun ⟨y, h₁, h₂⟩ => by
        revert h₁ h₂
        induction y using Quotient.ind
        intro h₁ h₂
        exact ⟨_, h₁, h₂⟩⟩

theorem collapse_mk_rel (p : Rep L X) (a : L) (x y : X) :
    (p.collapse.F a).r (Quotient.mk _ x) (Quotient.mk _ y) ↔ (p.F a).r x y := Iff.rfl

theorem collapse_bot (p : Rep L X) : p.collapse.F ⊥ = ⊥ := by
  apply Setoid.ext
  exact Quotient.ind₂ fun x y =>
    show (p.F ⊥).r x y ↔ Quotient.mk (p.F ⊥) x = Quotient.mk (p.F ⊥) y from Quotient.eq.symm

theorem collapse_top (p : Rep L X) (h : p.F ⊤ = ⊤) : p.collapse.F ⊤ = ⊤ := by
  apply Setoid.eq_top_iff.mpr
  apply Quotient.ind₂
  intro x y
  rw [collapse_mk_rel, h]
  trivial

noncomputable def collapseQuotEquiv (p : Rep L X) (a : L) :
    Quotient (p.collapse.F a) ≃ Quotient (p.F a) := by
  have h : p.collapse.F a = Setoid.ker (Quot.mapRight (p.mono (bot_le : ⊥ ≤ a))) := by
    apply Setoid.ext
    exact Quotient.ind₂ fun x y =>
      show (p.F a).r x y ↔ Quotient.mk (p.F a) x = Quotient.mk (p.F a) y from Quotient.eq.symm
  rw [h]
  exact Setoid.quotientQuotientEquivQuotient (p.F ⊥) (p.F a) (p.mono bot_le)

end Rep

/-- In a grid of two complementary commuting equivalences, each class of one
equivalence is a transversal to the other. -/
noncomputable def classEquivQuot {X : Type} {r s : Setoid X} (x : X)
    (hi : r ⊓ s = ⊥) (hs : r ⊔ s = ⊤) (hc : Commutes r s) :
    Rep.Class r x ≃ Quotient s := by
  refine Equiv.ofBijective (fun y : Rep.Class r x => Quotient.mk s y.1) ⟨?_, ?_⟩
  · intro a b h
    apply Subtype.ext
    have h' : (r ⊓ s).r a.1 b.1 :=
      ⟨r.trans' (r.symm' a.2) b.2, Quotient.exact h⟩
    rwa [hi] at h'
  · apply Quotient.ind
    intro z
    have h : (r ⊔ s).r x z := hs ▸ True.intro
    obtain ⟨y, hy, hz⟩ := (sup_iff_comp hc x z).mp h
    exact ⟨⟨y, hy⟩, Quotient.sound hz⟩

end Mo461875

open OMA.S_mo_461875

namespace Mo461875

/-- The coordinate axes, coordinate planes, and plane with coordinate sum zero. -/
structure Frame (L : Type) [Lattice L] [BoundedOrder L] where
  C : Fin 3 → L
  A : Fin 3 → L
  S : L
  separates : C 0 ⊓ (C 1 ⊓ C 2) = ⊥
  offAxis : ∀ {i j}, j ≠ i → A i ≤ C j
  meetC : ∀ i, A i ⊓ C i = ⊥
  joinC : ∀ i, A i ⊔ C i = ⊤
  meetS : ∀ i, A i ⊓ S = ⊥
  joinS : ∀ i, A i ⊔ S = ⊤
  slice : ∀ i, ((S ⊓ C i) ⊔ A i) ⊓ C i = S ⊓ C i

namespace Frame

variable {L X : Type} [Lattice L] [BoundedOrder L]

def dropped (w : Frame L) (i : Fin 3) : L := (w.S ⊓ w.C i) ⊔ w.A i

def diag (w : Frame L) : L := ((w.dropped 0 ⊓ w.dropped 1) ⊔ w.A 2) ⊓ w.C 2

noncomputable def axisQuot (w : Frame L) (p : Rep L X) (hb : p.F ⊥ = ⊥)
    (ht : p.F ⊤ = ⊤) (o : X) (i : Fin 3) :
    Rep.Class (p.F (w.A i)) o ≃ Quotient (p.F (w.C i)) :=
  classEquivQuot o (by rw [← map_inf, w.meetC, hb]) (by rw [← map_sup, w.joinC, ht])
    (p.commute _ _)

noncomputable def axisSum (w : Frame L) (p : Rep L X) (hb : p.F ⊥ = ⊥)
    (ht : p.F ⊤ = ⊤) (o : X) (i : Fin 3) :
    Rep.Class (p.F (w.A i)) o ≃ Quotient (p.F w.S) :=
  classEquivQuot o (by rw [← map_inf, w.meetS, hb]) (by rw [← map_sup, w.joinS, ht])
    (p.commute _ _)

noncomputable def coord (w : Frame L) (p : Rep L X) (hb : p.F ⊥ = ⊥)
    (ht : p.F ⊤ = ⊤) (o : X) (x : X) (i : Fin 3) : Quotient (p.F w.S) :=
  w.axisSum p hb ht o i
    ((w.axisQuot p hb ht o i).symm (Quotient.mk (p.F (w.C i)) x))

theorem coord_rel (w : Frame L) (p : Rep L X) (hb : p.F ⊥ = ⊥)
    (ht : p.F ⊤ = ⊤) (o x y : X) (i : Fin 3) :
    w.coord p hb ht o x i = w.coord p hb ht o y i ↔ (p.F (w.C i)).r x y := by
  unfold coord
  rw [(w.axisSum p hb ht o i).apply_eq_iff_eq, (w.axisQuot p hb ht o i).symm.apply_eq_iff_eq]
  exact Quotient.eq

theorem coord_axis (w : Frame L) (p : Rep L X) (hb : p.F ⊥ = ⊥)
    (ht : p.F ⊤ = ⊤) (o x : X) (i : Fin 3) (h : (p.F (w.A i)).r o x) :
    w.coord p hb ht o x i = Quotient.mk (p.F w.S) x := by
  change w.axisSum p hb ht o i
    ((w.axisQuot p hb ht o i).symm (w.axisQuot p hb ht o i ⟨x, h⟩)) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem coord_update (w : Frame L) (p : Rep L X) (hb : p.F ⊥ = ⊥)
    (ht : p.F ⊤ = ⊤) (o x : X) (i : Fin 3) (v : Quotient (p.F w.S)) :
    ∃ y, (p.F (w.A i)).r x y ∧
      w.coord p hb ht o y = Function.update (w.coord p hb ht o x) i v := by
  let z := (w.axisSum p hb ht o i).symm v
  have hz : (p.F (w.A i ⊔ w.C i)).r x z.1 := by rw [w.joinC, ht]; trivial
  obtain ⟨y, hxy, hyz⟩ := (p.sup_rel _ _ _ _).mp hz
  refine ⟨y, hxy, ?_⟩
  funext j
  by_cases hij : j = i
  · subst j
    rw [Function.update_self, (w.coord_rel p hb ht o y z.1 i).mpr hyz,
      w.coord_axis p hb ht o z.1 i z.2]
    exact (w.axisSum p hb ht o i).apply_symm_apply v
  · rw [Function.update_of_ne hij]
    exact (w.coord_rel p hb ht o x y j).mpr (p.mono (w.offAxis hij) hxy) |>.symm

theorem coord_bij (w : Frame L) (p : Rep L X) (hb : p.F ⊥ = ⊥)
    (ht : p.F ⊤ = ⊤) (o : X) : Function.Bijective (w.coord p hb ht o) := by
  constructor
  · intro x y h
    have hc i := (w.coord_rel p hb ht o x y i).mp (congrFun h i)
    have he : (p.F (w.C 0 ⊓ (w.C 1 ⊓ w.C 2))).r x y :=
      (p.inf_rel _ _ _ _).mpr ⟨hc 0, (p.inf_rel _ _ _ _).mpr ⟨hc 1, hc 2⟩⟩
    rwa [w.separates, hb] at he
  · intro v
    obtain ⟨x, _, hx⟩ := w.coord_update p hb ht o o 0 (v 0)
    obtain ⟨y, _, hy⟩ := w.coord_update p hb ht o x 1 (v 1)
    obtain ⟨z, _, hz⟩ := w.coord_update p hb ht o y 2 (v 2)
    refine ⟨z, ?_⟩
    rw [hz, hy, hx]
    funext i
    fin_cases i <;> simp [Function.update]

theorem involution_card_mod_two {V : Type} [Finite V] (f : V → V)
    (hf : Function.Involutive f) :
    Nat.card V % 2 = Nat.card {v : V // f v = v} % 2 := by
  classical
  let _ := Fintype.ofFinite V
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F : Function.End V := f
  have hp : F ^ ((2 : ℕ)^1) = 1 := by
    rw [pow_one, pow_two]
    funext v
    exact hf v
  have h := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) hp
  rw [← Nat.card_eq_fintype_card (α := V),
    ← Nat.card_eq_fintype_card (α := ↥(Function.fixedPoints F))] at h
  change Nat.card V % 2 = Nat.card {v : V // f v = v} % 2 at h
  exact h

/-- The shared coordinate has even size in characteristic two and odd size
when the diagonal intersects the sum plane only at the origin. -/
theorem parity (w : Frame L) (p : Rep L X) [Finite X] (hb : p.F ⊥ = ⊥)
    (ht : p.F ⊤ = ⊤) (o : X) :
    (w.diag ≤ w.S → Nontrivial (Quotient (p.F w.S)) →
      Nat.card (Quotient (p.F w.S)) % 2 = 0) ∧
    (w.diag ⊓ w.S = ⊥ → Nat.card (Quotient (p.F w.S)) % 2 = 1) := by
  classical
  let V := Quotient (p.F w.S)
  let z : V := Quotient.mk _ o
  let E := Equiv.ofBijective (w.coord p hb ht o) (w.coord_bij p hb ht o)
  let label (u : Fin 3 → V) : V := Quotient.mk _ (E.symm u)
  let g (a b c : V) : V := label ![a, b, c]
  have hC (i : Fin 3) (u v : Fin 3 → V) :
      (p.F (w.C i)).r (E.symm u) (E.symm v) ↔ u i = v i := by
    rw [← w.coord_rel p hb ht o]
    change E (E.symm u) i = E (E.symm v) i ↔ _
    simp
  have hA (i : Fin 3) (u v : Fin 3 → V) :
      (p.F (w.A i)).r (E.symm u) (E.symm v) ↔ ∀ j, j ≠ i → u j = v j := by
    constructor
    · intro h j hj
      exact (hC j u v).mp (p.mono (w.offAxis hj) h)
    · intro h
      obtain ⟨x, hx, he⟩ := w.coord_update p hb ht o (E.symm u) i (v i)
      change E x = Function.update (E (E.symm u)) i (v i) at he
      rw [E.apply_symm_apply] at he
      have h' : E x = v := by
        rw [he]
        funext j
        by_cases hj : j = i
        · subst j
          simp
        · simpa [Function.update_of_ne hj] using h j hj
      rwa [show x = E.symm v from E.injective (h'.trans (E.apply_symm_apply v).symm)] at hx
  have hS (u v : Fin 3 → V) :
      (p.F w.S).r (E.symm u) (E.symm v) ↔ label u = label v := Quotient.eq.symm
  have h0 : E o = ![z, z, z] := by
    funext i
    change w.coord p hb ht o o i = _
    rw [w.coord_axis p hb ht o o i ((p.F (w.A i)).refl' o)]
    fin_cases i <;> rfl
  have un (i : Fin 3) (v : V) : label (Function.update ![z, z, z] i v) = v := by
    let u := Function.update ![z, z, z] i v
    have ha : (p.F (w.A i)).r o (E.symm u) := by
      rw [← E.symm_apply_apply o, h0]
      apply (hA i _ _).mpr
      intro j hj
      simp [u, Function.update_of_ne hj]
    have he := w.coord_axis p hb ht o (E.symm u) i ha
    change E (E.symm u) i = label u at he
    rw [E.apply_symm_apply] at he
    simpa [u] using he.symm
  have u0 (a : V) : g a z z = a := by
    have he : Function.update ![z, z, z] 0 a = ![a, z, z] := by
      funext j
      fin_cases j <;> simp [Function.update]
    simpa only [he] using un 0 a
  have u1 (a : V) : g z a z = a := by
    have he : Function.update ![z, z, z] 1 a = ![z, a, z] := by
      funext j
      fin_cases j <;> simp [Function.update]
    simpa only [he] using un 1 a
  have u2 (a : V) : g z z a = a := by
    have he : Function.update ![z, z, z] 2 a = ![z, z, a] := by
      funext j
      fin_cases j <;> simp [Function.update]
    simpa only [he] using un 2 a
  have hO (i : Fin 3) (u v : Fin 3 → V) (t : V)
      (h : (p.F (w.dropped i)).r (E.symm u) (E.symm v)) :
      (p.F (w.dropped i)).r (E.symm (Function.update u i t))
        (E.symm (Function.update v i t)) := by
    have hl (m : Fin 3 → V) :
        (p.F (w.dropped i)).r (E.symm m) (E.symm (Function.update m i t)) :=
      p.mono le_sup_right ((hA i _ _).mpr fun j hj => by simp [Function.update_of_ne hj])
    exact (p.F (w.dropped i)).trans' ((p.F (w.dropped i)).symm' (hl u))
      ((p.F (w.dropped i)).trans' h (hl v))
  have hSlice (i : Fin 3) (u v : Fin 3 → V) (t : V) :
      (p.F (w.dropped i)).r (E.symm u) (E.symm v) ↔
        label (Function.update u i t) = label (Function.update v i t) := by
    have hc (m n : Fin 3 → V) : (p.F (w.C i)).r
        (E.symm (Function.update m i t)) (E.symm (Function.update n i t)) :=
      (hC i _ _).mpr (by simp)
    constructor
    · intro h
      have he := (p.inf_rel (w.dropped i) (w.C i) _ _).mpr ⟨hO i u v t h, hc u v⟩
      change (p.F (((w.S ⊓ w.C i) ⊔ w.A i) ⊓ w.C i)).r _ _ at he
      rw [w.slice] at he
      exact (hS _ _).mp ((p.inf_rel _ _ _ _).mp he).1
    · intro h
      have hh := (p.inf_rel (w.S) (w.C i) _ _).mpr ⟨(hS _ _).mpr h, hc u v⟩
      have h' := hO i (Function.update u i t) (Function.update v i t) (u i)
          (p.mono (show w.S ⊓ w.C i ≤ w.dropped i from le_sup_left) hh)
      have hu : Function.update (Function.update u i t) i (u i) = u := by simp
      have hv : Function.update (Function.update v i t) i (u i) = Function.update v i (u i) := by simp
      rw [hu, hv] at h'
      exact (p.F (w.dropped i)).trans' h'
        ((p.F (w.dropped i)).symm' (p.mono le_sup_right
          ((hA i _ _).mpr fun j hj => by simp [Function.update_of_ne hj])))
  have upd0 (a b c d : V) : Function.update ![a, b, c] (0 : Fin 3) d = ![d, b, c] := by
    funext j
    fin_cases j <;> simp [Function.update]
  have upd1 (a b c d : V) : Function.update ![a, b, c] (1 : Fin 3) d = ![a, d, c] := by
    funext j
    fin_cases j <;> simp [Function.update]
  have upd2 (a b c d : V) : Function.update ![a, b, c] (2 : Fin 3) d = ![a, b, d] := by
    funext j
    fin_cases j <;> simp [Function.update]
  have joinSlice (i : Fin 3) (u v : Fin 3 → V) (a b : V)
      (h : label (Function.update u i a) = label (Function.update v i a)) :
      label (Function.update u i b) = label (Function.update v i b) :=
    (hSlice i u v b).mp ((hSlice i u v a).mpr h)
  have m12 (a b c : V) : g a b c = g (g a b z) z c := by
    have h := joinSlice 2 ![a, b, z] ![g a b z, z, z] z c (by
      simp only [upd2]
      exact (u0 (g a b z)).symm)
    simpa only [upd2] using h
  have m23 (a b c : V) : g a b c = g a z (g z b c) := by
    have h := joinSlice 0 ![z, b, c] ![z, z, g z b c] z a (by
      simp only [upd0]
      exact (u2 (g z b c)).symm)
    simpa only [upd0] using h
  have m13 (a b c : V) : g a b c = g z b (g a z c) := by
    have h := joinSlice 1 ![a, z, c] ![z, z, g a z c] z b (by
      simp only [upd1]
      exact (u2 (g a z c)).symm)
    simpa only [upd1] using h
  let f (a b : V) := g a b z
  have fz (a : V) : f a z = a := u0 a
  have zf (a : V) : f z a = a := u1 a
  have f13 (a b : V) : g a z b = f a b := by
    simpa only [f, u1] using (m23 a b z).symm
  have f23 (a b : V) : g z a b = f a b := by
    simpa only [u1, f13] using m12 z a b
  have assoc (a b c : V) : f (f a b) c = f a (f b c) := by
    calc
      _ = g (g a b z) z c := (f13 _ _).symm
      _ = g a b c := (m12 a b c).symm
      _ = g a z (g z b c) := m23 a b c
      _ = _ := by rw [f13, f23]
  have comm (a b : V) : f a b = f b a := by
    simpa only [f, u0, f23] using m13 a b z
  have hExists (a : V) : ∃ b, f a b = z := by
    obtain ⟨x, hx⟩ := (w.axisSum p hb ht (E.symm ![a, z, z]) 2).surjective z
    have hj := (hA 2 ![a, z, z] (E x.1)).mp (by simpa only [E.symm_apply_apply] using x.2)
    have he : E x.1 = ![a, z, E x.1 2] := by
      funext j
      fin_cases j
      · exact (hj 0 (by decide)).symm
      · exact (hj 1 (by decide)).symm
      · rfl
    refine ⟨E x.1 2, ?_⟩
    rw [← f13]
    change label ![a, z, E x.1 2] = z
    rw [← he]
    change Quotient.mk (p.F w.S) x.1 = z at hx
    simpa only [label, E.symm_apply_apply] using hx
  have diagonal (a : V) : (p.F w.diag).r o (E.symm ![a, a, z]) := by
    obtain ⟨b, hb'⟩ := hExists a
    let u : Fin 3 → V := ![a, a, b]
    let v : Fin 3 → V := ![z, z, z]
    have h₁ : (p.F (w.dropped 0)).r (E.symm v) (E.symm u) :=
      (hSlice 0 v u z).mpr (by
        simpa only [u, v, upd0, show label ![z, z, z] = z from u0 z, show label ![z, a, b] =
          f a b from f23 a b] using hb'.symm)
    have h₂ : (p.F (w.dropped 1)).r (E.symm v) (E.symm u) :=
      (hSlice 1 v u z).mpr (by
        simpa only [u, v, upd1, show label ![z, z, z] = z from u0 z, show label ![a, z, b] =
          f a b from f13 a b] using hb'.symm)
    have he : E.symm v = o := by
      change E.symm ![z, z, z] = o
      rw [← h0, E.symm_apply_apply]
    apply (p.inf_rel _ _ _ _).mpr
    constructor
    · apply (p.sup_rel _ _ _ _).mpr
      refine ⟨E.symm u, ?_, (hA 2 _ _).mpr ?_⟩
      · rw [← he]
        exact (p.inf_rel _ _ _ _).mpr ⟨h₁, h₂⟩
      · intro j hj
        fin_cases j
        · rfl
        · rfl
        · exact (hj rfl).elim
    · rw [← he]
      exact (hC 2 v _).mpr rfl
  constructor
  · intro hd hn
    have sq (v : V) : f v v = z := by
      have h := p.mono hd (diagonal v)
      rw [← E.symm_apply_apply o, h0] at h
      exact ((hS _ _).mp h).symm.trans (u0 z)
    obtain ⟨a, ha⟩ := exists_ne z
    have hInv : Function.Involutive (f a) := by
      intro b
      rw [← assoc, sq, zf]
    have hnFix : IsEmpty {b : V // f a b = b} :=
      ⟨fun b => ha (by
        have h := congrArg (fun c => f c b.1) b.2
        rwa [assoc, sq, fz] at h)⟩
    have hc : Nat.card {b : V // f a b = b} = 0 := Nat.card_eq_zero.mpr (.inl hnFix)
    simpa only [hc, Nat.zero_mod] using involution_card_mod_two (f a) hInv
  · intro hd
    let inv (a : V) : V := Classical.choose (hExists a)
    have inv_mul (a : V) : f a (inv a) = z := Classical.choose_spec (hExists a)
    have uniqueness (a b c : V) (hb' : f a b = z) (hc' : f a c = z) : b = c := by
      calc
        b = f z b := (zf b).symm
        _ = f (f c a) b := by rw [comm c a, hc']
        _ = f c (f a b) := assoc _ _ _
        _ = c := by rw [hb', fz]
    have hi : Function.Involutive inv := fun a =>
      uniqueness (inv a) (inv (inv a)) a (inv_mul _) ((comm _ _).trans (inv_mul a))
    have fix (a : V) (ha : inv a = a) : a = z := by
      have hsq : f a a = z := (congrArg (f a) ha.symm).trans (inv_mul a)
      have he : (p.F (w.diag ⊓ w.S)).r o (E.symm ![a, a, z]) := by
        apply (p.inf_rel _ _ _ _).mpr
        refine ⟨diagonal a, ?_⟩
        rw [← E.symm_apply_apply o, h0]
        exact (hS _ _).mpr ((u0 z).trans hsq.symm)
      rw [hd, hb] at he
      have hEq : E o = ![a, a, z] := by rw [he, E.apply_symm_apply]
      rw [h0] at hEq
      exact (congrFun hEq 0).symm
    let _ : Unique {a : V // inv a = a} :=
      ⟨⟨⟨z, uniqueness z (inv z) z (inv_mul z) (fz z)⟩⟩,
        fun a => Subtype.ext (fix a.1 a.2)⟩
    simpa only [Nat.card_unique, Nat.mod_eq_of_lt (by decide : 1 < 2)] using
      involution_card_mod_two inv hi

end Frame
end Mo461875

namespace Mo461875

abbrev Vec (K : Type) := Fin 3 → K
abbrev Plane (K : Type) [Field K] := Submodule K (Vec K)

section Geometry
variable (K : Type) [Field K]

def cp (i : Fin 3) : Plane K := LinearMap.ker (LinearMap.proj i)

def ax (i : Fin 3) : Plane K where
  carrier := {x | ∀ j, j ≠ i → x j = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun ha hb j hj => by simp [ha j hj, hb j hj]
  smul_mem' := fun a x hx j hj => by simp [hx j hj]

def total : Vec K →ₗ[K] K := ∑ i, LinearMap.proj i

def sumPlane : Plane K := (total K).ker

theorem mem_cp (i : Fin 3) (x : Vec K) : x ∈ cp K i ↔ x i = 0 := Iff.rfl

theorem mem_ax (i : Fin 3) (x : Vec K) : x ∈ ax K i ↔ ∀ j, j ≠ i → x j = 0 := Iff.rfl

theorem total_val (x : Vec K) : total K x = x 0 + x 1 + x 2 := by
  simp [total, Fin.sum_univ_three, add_assoc]

theorem total_axis (i : Fin 3) (x : Vec K) (hx : x ∈ ax K i) : total K x = x i := by
  change ∀ j, j ≠ i → x j = 0 at hx
  simp only [total, LinearMap.sum_apply, LinearMap.proj_apply]
  exact Finset.sum_eq_single i (fun j _ hj => hx j hj) (fun h => (h (Finset.mem_univ i)).elim)

theorem ax_single (i : Fin 3) (c : K) : Pi.single i c ∈ ax K i :=
  fun _ hj => Pi.single_eq_of_ne (M := fun _ : Fin 3 => K) hj c

theorem total_single (i : Fin 3) (c : K) : total K (Pi.single i c) = c := by
  rw [total_axis K i _ (ax_single K i c), Pi.single_eq_same]

theorem mem_dropped (i : Fin 3) (x : Vec K) :
    x ∈ ((sumPlane K ⊓ cp K i) ⊔ ax K i) ↔ total K x = x i := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨v, ⟨hv, hvi⟩, u, hu, rfl⟩
    change total K v = 0 at hv
    change v i = 0 at hvi
    simp [hv, hvi, total_axis K i u hu]
  · intro h
    let y : Vec K := Pi.single i (x i)
    have hy : total K y = x i := total_single K i (x i)
    have hyi : y i = x i := Pi.single_eq_same (M := fun _ : Fin 3 => K) i (x i)
    refine ⟨x - y, ⟨?_, ?_⟩, y, ax_single K i _, sub_add_cancel _ _⟩
    · change total K (x - y) = 0
      rw [map_sub, h, hy, sub_self]
    · change (x - y) i = 0
      simp [hyi]

def fieldFrame : Frame (Plane K) where
  C := cp K
  A := ax K
  S := sumPlane K
  separates := by
    apply le_antisymm _ bot_le
    intro x hx
    have h0 : x 0 = 0 := hx.1
    have h1 : x 1 = 0 := hx.2.1
    have h2 : x 2 = 0 := hx.2.2
    rw [Submodule.mem_bot]
    funext i
    fin_cases i <;> assumption
  offAxis := fun hj x hx => hx _ hj
  meetC := fun i => by
    apply le_antisymm _ bot_le
    intro x hx
    have hxi : x i = 0 := hx.2
    rw [Submodule.mem_bot]
    funext j
    by_cases h : j = i
    · subst j
      exact hxi
    · exact hx.1 j h
  joinC := fun i => by
    apply top_unique
    intro x _
    let y : Vec K := Pi.single i (x i)
    apply Submodule.mem_sup.mpr
    refine ⟨y, ax_single K i _, x - y, ?_, add_sub_cancel _ _⟩
    change (x - y) i = 0
    simp [y]
  meetS := fun i => by
    apply le_antisymm _ bot_le
    intro x hx
    have hxi : total K x = 0 := hx.2
    rw [total_axis K i x hx.1] at hxi
    rw [Submodule.mem_bot]
    funext j
    by_cases h : j = i
    · subst j
      exact hxi
    · exact hx.1 j h
  joinS := fun i => by
    apply top_unique
    intro x _
    let y : Vec K := Pi.single i (total K x)
    apply Submodule.mem_sup.mpr
    refine ⟨y, ax_single K i _, x - y, ?_, add_sub_cancel _ _⟩
    change total K (x - y) = 0
    rw [map_sub, show total K y = total K x from total_single K i _, sub_self]
  slice := fun i => by
    ext x
    simp only [Submodule.mem_inf, mem_dropped, mem_cp]
    change (total K x = x i ∧ x i = 0) ↔ (total K x = 0 ∧ x i = 0)
    constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨by simpa only [h'] using h, h'⟩

theorem diag_mem (x : Vec K) (hx : x ∈ (fieldFrame K).diag) :
    x 0 = x 1 ∧ x 2 = 0 := by
  change x ∈ (((fieldFrame K).dropped 0 ⊓ (fieldFrame K).dropped 1) ⊔ ax K 2) ⊓ cp K 2 at hx
  have h2 : x 2 = 0 := hx.2
  obtain ⟨v, ⟨hv0, hv1⟩, u, hu, he⟩ := Submodule.mem_sup.mp hx.1
  have g0 := (mem_dropped K 0 v).mp hv0
  have g1 := (mem_dropped K 1 v).mp hv1
  refine ⟨?_, h2⟩
  rw [← he]
  simp only [Pi.add_apply, hu 0 (by decide), hu 1 (by decide), add_zero]
  exact g0.symm.trans g1

theorem cp_ne_top (i : Fin 3) : cp K i ≠ ⊤ := by
  intro h
  have hx : Pi.single i (1 : K) ∈ cp K i := h.symm ▸ Submodule.mem_top
  exact one_ne_zero ((Pi.single_eq_same (M := fun _ : Fin 3 => K) i (1 : K)).symm.trans ((mem_cp K i _).mp hx))

theorem ax_ne_bot (i : Fin 3) : ax K i ≠ ⊥ := by
  intro h
  have hx : (Pi.single i (1 : K) : Vec K) ∈ (⊥ : Plane K) := h ▸ ax_single K i 1
  rw [Submodule.mem_bot] at hx
  exact one_ne_zero ((Pi.single_eq_same (M := fun _ : Fin 3 => K) i (1 : K)).symm.trans (congrFun hx i))

theorem sup_cp_of_not_le (i : Fin 3) (U : Plane K) (h : ¬ U ≤ cp K i) :
    U ⊔ cp K i = ⊤ := by
  classical
  have he : ∃ v : Vec K, v ∈ U ∧ v i ≠ 0 := by
    by_contra! hh
    exact h (fun v hv => (mem_cp K i v).mpr (hh v hv))
  obtain ⟨v, hv, hi⟩ := he
  apply top_unique
  intro x _
  let y := (x i / v i) • v
  apply Submodule.mem_sup.mpr
  refine ⟨y, U.smul_mem _ hv, x - y, ?_, add_sub_cancel _ _⟩
  change x i - (x i / v i) * v i = 0
  rw [div_mul_cancel₀ _ hi, sub_self]

theorem inf_ax_of_not_le (i : Fin 3) (U : Plane K) (h : ¬ ax K i ≤ U) :
    ax K i ⊓ U = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  by_contra hh
  have hi : x i ≠ 0 := by
    intro hz
    apply hh
    rw [Submodule.mem_bot]
    funext j
    by_cases hj : j = i
    · subst j
      exact hz
    · exact hx.1 j hj
  apply h
  intro y hy
  have he : (y i / x i) • x = y := by
    funext j
    by_cases hj : j = i
    · subst j
      exact div_mul_cancel₀ _ hi
    · change (y i / x i) * x j = y j
      rw [hx.1 j hj, hy j hj, mul_zero]
  exact he ▸ U.smul_mem _ hx.2

end Geometry

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

theorem diag_two : (fieldFrame (ZMod 2)).diag ≤ (fieldFrame (ZMod 2)).S := by
  intro x hx
  obtain ⟨h01, h2⟩ := diag_mem _ _ hx
  change total (ZMod 2) x = 0
  rw [total_val, h2, add_zero, ← h01, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

theorem diag_three : (fieldFrame (ZMod 3)).diag ⊓ (fieldFrame (ZMod 3)).S = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  obtain ⟨h01, h2⟩ := diag_mem _ _ hx.1
  have hs : total (ZMod 3) x = 0 := hx.2
  rw [total_val, h2, add_zero, ← h01, ← two_mul] at hs
  have h0 : x 0 = 0 := (mul_eq_zero.mp hs).resolve_left (by decide)
  have h1 : x 1 = 0 := h01.symm.trans h0
  rw [Submodule.mem_bot]
  funext i
  fin_cases i <;> assumption

end Mo461875

open OMA.S_mo_461875

namespace Mo461875

theorem commute_symm {X : Type} {r s : Setoid X} (h : Commutes r s) : Commutes s r := by
  intro x y z h₁ h₂
  obtain ⟨v, hv₁, hv₂⟩ := h z y x (r.symm' h₂) (s.symm' h₁)
  exact ⟨v, r.symm' hv₂, s.symm' hv₁⟩

theorem commute_of_le {X : Type} {r s : Setoid X} (h : r ≤ s) : Commutes r s :=
  fun _ _ z h₁ h₂ => ⟨z, s.trans' (h h₁) h₂, r.refl' z⟩

section Gluing
variable {L M X : Type} [Lattice L] [BoundedOrder L] [Lattice M] [BoundedOrder M]
variable (p : Rep L X) (q : Rep M X) (c : L) (a : M)
variable (h₀ : p.F c = q.F ⊥) (h₁ : p.F ⊤ = q.F a)

include h₀ h₁ in
theorem glue_sup (l : L) (m : M) (hl : l ⊔ c = ⊤) :
    p.F l ⊔ q.F m = q.F (a ⊔ m) := by
  rw [map_sup]
  apply le_antisymm
  · exact sup_le ((show p.F l ≤ q.F a from h₁ ▸ p.mono le_top).trans le_sup_left) le_sup_right
  · apply sup_le _ le_sup_right
    rw [← h₁, ← hl, map_sup, h₀]
    exact sup_le_sup_left (q.mono bot_le) _

include h₀ h₁ in
theorem glue_inf (l : L) (m : M) (hm : a ⊓ m = ⊥) :
    p.F l ⊓ q.F m = p.F (l ⊓ c) := by
  rw [map_inf]
  have ha : p.F l ≤ q.F a := h₁ ▸ p.mono le_top
  have he : q.F a ⊓ q.F m = p.F c := by rw [← map_inf, hm, ← h₀]
  apply le_antisymm
  · exact le_inf inf_le_left (he ▸ inf_le_inf_right _ ha)
  · exact inf_le_inf_left _ (h₀ ▸ q.mono bot_le)

include h₀ h₁ in
theorem glue_commute (l : L) (m : M) (hl : ¬ l ≤ c → l ⊔ c = ⊤) :
    Commutes (p.F l) (q.F m) := by
  by_cases h : l ≤ c
  · exact commute_of_le ((p.mono h).trans (h₀ ▸ q.mono bot_le))
  · intro x y z hxy hyz
    have he : p.F l ≤ q.F a := h₁ ▸ p.mono le_top
    obtain ⟨v, hxv, hvz⟩ := q.commute a m x y z (he hxy) hyz
    have hvz' : (p.F (c ⊔ l)).r v z := by rw [sup_comm, hl h, h₁]; exact hvz
    obtain ⟨w, hvw, hwz⟩ := (p.sup_rel c l v z).mp hvz'
    have hcm : p.F c ≤ q.F m := h₀ ▸ q.mono bot_le
    exact ⟨w, (q.F m).trans' hxv (hcm hvw), hwz⟩

/-- Glue the top edge of one representation to the bottom edge of the other. -/
def glued (hc : ∀ l, ¬ l ≤ c → l ⊔ c = ⊤) (ha : ∀ m, ¬ a ≤ m → a ⊓ m = ⊥) :
    Sublattice (Setoid X) := by
  let U := Set.range p.F ∪ Set.range q.F
  have hs (l : L) (m : M) : p.F l ⊔ q.F m ∈ U := by
    by_cases h : l ≤ c
    · have hle : p.F l ≤ q.F m := (p.mono h).trans (h₀ ▸ q.mono bot_le)
      rw [sup_eq_right.mpr hle]
      exact Or.inr ⟨m, rfl⟩
    · rw [glue_sup p q c a h₀ h₁ l m (hc l h)]
      exact Or.inr ⟨a ⊔ m, rfl⟩
  have hi (l : L) (m : M) : p.F l ⊓ q.F m ∈ U := by
    by_cases h : a ≤ m
    · have hle : p.F l ≤ q.F m := (h₁ ▸ p.mono le_top : p.F l ≤ q.F a).trans (q.mono h)
      rw [inf_eq_left.mpr hle]
      exact Or.inl ⟨l, rfl⟩
    · rw [glue_inf p q c a h₀ h₁ l m (ha m h)]
      exact Or.inl ⟨l ⊓ c, rfl⟩
  refine { carrier := U, supClosed' := ?_, infClosed' := ?_ }
  · rintro _ (⟨l, rfl⟩ | ⟨m, rfl⟩) _ (⟨l', rfl⟩ | ⟨m', rfl⟩)
    · exact Or.inl ⟨l ⊔ l', map_sup p.F l l'⟩
    · exact hs l m'
    · rw [sup_comm]; exact hs l' m
    · exact Or.inr ⟨m ⊔ m', map_sup q.F m m'⟩
  · rintro _ (⟨l, rfl⟩ | ⟨m, rfl⟩) _ (⟨l', rfl⟩ | ⟨m', rfl⟩)
    · exact Or.inl ⟨l ⊓ l', map_inf p.F l l'⟩
    · exact hi l m'
    · rw [inf_comm]; exact hi l' m
    · exact Or.inr ⟨m ⊓ m', map_inf q.F m m'⟩

variable (hc : ∀ l, ¬ l ≤ c → l ⊔ c = ⊤) (ha : ∀ m, ¬ a ≤ m → a ⊓ m = ⊥)

def glueLeft : LatticeHom L (glued p q c a h₀ h₁ hc ha) where
  toFun l := ⟨p.F l, Or.inl ⟨l, rfl⟩⟩
  map_inf' l l' := Subtype.ext (map_inf p.F l l')
  map_sup' l l' := Subtype.ext (map_sup p.F l l')

def glueRight : LatticeHom M (glued p q c a h₀ h₁ hc ha) where
  toFun m := ⟨q.F m, Or.inr ⟨m, rfl⟩⟩
  map_inf' m m' := Subtype.ext (map_inf q.F m m')
  map_sup' m m' := Subtype.ext (map_sup q.F m m')

theorem finite_glued [Finite L] [Finite M] : Finite (glued p q c a h₀ h₁ hc ha) := by
  apply Finite.of_surjective (Sum.elim (glueLeft p q c a h₀ h₁ hc ha) (glueRight p q c a h₀ h₁ hc ha))
  rintro ⟨_, (⟨l, rfl⟩ | ⟨m, rfl⟩)⟩
  · exact ⟨Sum.inl l, rfl⟩
  · exact ⟨Sum.inr m, rfl⟩

theorem linear_glued :
    IsLinearRep (fun l : glued p q c a h₀ h₁ hc ha => (l : Setoid X)) := by
  refine ⟨Subtype.val_injective, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  rintro ⟨_, (⟨l, rfl⟩ | ⟨m, rfl⟩)⟩ ⟨_, (⟨l', rfl⟩ | ⟨m', rfl⟩)⟩
  · exact p.commute l l'
  · exact glue_commute p q c a h₀ h₁ l m' (hc l)
  · exact commute_symm (glue_commute p q c a h₀ h₁ l' m (hc l'))
  · exact q.commute m m'

end Gluing

section Quotient
variable {L X : Type} [Lattice L] [BoundedOrder L]

noncomputable def collapseClassEquiv (p : Rep L X) (a : L) (x : X) :
    Rep.Class (p.collapse.F a) (Quotient.mk _ x) ≃
      Quotient ((p.F ⊥).comap (Subtype.val : Rep.Class (p.F a) x → X)) :=
  Equiv.subtypeQuotientEquivQuotientSubtype
    (fun y => (p.F a).r x y) (fun y => (p.collapse.F a).r (Quotient.mk _ x) y)
    (fun _ => Iff.rfl) (fun _ _ => Iff.rfl)

noncomputable def restrictClassEquiv {X : Type} (r s t : Setoid X) (h : s ≤ t) (x : X) :
    Quotient ((r.comap (Subtype.val : Rep.Class t x → X)).comap
      (Subtype.val : Rep.Class (s.comap (Subtype.val : Rep.Class t x → X)) ⟨x, t.refl' x⟩ →
        Rep.Class t x)) ≃
      Quotient (r.comap (Subtype.val : Rep.Class s x → X)) := by
  let e : Rep.Class (s.comap (Subtype.val : Rep.Class t x → X)) ⟨x, t.refl' x⟩ ≃
      Rep.Class s x :=
    ⟨fun y => ⟨y.1.1, y.2⟩, fun y => ⟨⟨y.1, h y.2⟩, y.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  exact Quotient.congr e (fun _ _ => Iff.rfl)

end Quotient

end Mo461875

namespace Mo461875

namespace Rep

/-- Take all functions into a linear representation, imposing each relation pointwise. -/
def power {L X : Type} [Lattice L] (p : Rep L X) (I : Type) : Rep L (I → X) := by
  let f (a : L) : Setoid (I → X) :=
    ⟨fun x y => ∀ i, (p.F a).r (x i) (y i),
      ⟨fun x i => (p.F a).refl' (x i),
       fun h i => (p.F a).symm' (h i),
       fun h₁ h₂ i => (p.F a).trans' (h₁ i) (h₂ i)⟩⟩
  refine ofComp f ?_ ?_
  · intro a b x z
    change (∀ i, (p.F (a ⊓ b)).r (x i) (z i)) ↔
      (∀ i, (p.F a).r (x i) (z i)) ∧ (∀ i, (p.F b).r (x i) (z i))
    simp only [p.inf_rel, forall_and]
  · intro a b x z
    change (∀ i, (p.F (a ⊔ b)).r (x i) (z i)) ↔
      ∃ y : I → X, (∀ i, (p.F a).r (x i) (y i)) ∧ (∀ i, (p.F b).r (y i) (z i))
    simp only [p.sup_rel]
    constructor
    · intro h
      choose y h₁ h₂ using h
      exact ⟨y, h₁, h₂⟩
    · rintro ⟨y, h₁, h₂⟩ i
      exact ⟨y i, h₁ i, h₂ i⟩

end Rep

def subgroupHom (K : Type) [Field K] : LatticeHom (Plane K) (AddSubgroup (Vec K)) where
  toFun := Submodule.toAddSubgroup
  map_inf' _ _ := rfl
  map_sup' U V := by
    ext x
    change x ∈ U ⊔ V ↔ x ∈ U.toAddSubgroup ⊔ V.toAddSubgroup
    rw [Submodule.mem_sup, AddSubgroup.mem_sup]
    rfl

def fieldRep (K : Type) [Field K] : Rep (Plane K) (Vec K) :=
  Rep.ofLinear (linearRep_of_addSubgroup (subgroupHom K) Submodule.toAddSubgroup_injective)

theorem finite_plane (K : Type) [Field K] [Finite K] : Finite (Plane K) :=
  Finite.of_injective (fun U : Plane K => (U : Set (Vec K))) SetLike.coe_injective

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

abbrev Stream (n : ℕ) := ℕ → ZMod n

/-- Both sequence spaces have the cardinality of the continuum. -/
noncomputable def streamEquiv : Stream 2 ≃ Stream 3 := by
  have size (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
      Cardinal.mk (Stream n) = Cardinal.continuum := by
    have hc : Cardinal.mk (ZMod n) = (n : Cardinal) := by
      rw [Cardinal.mk_fintype, ← Nat.card_eq_fintype_card, Nat.card_zmod]
    rw [Cardinal.mk_arrow, Cardinal.lift_uzero, Cardinal.lift_uzero, hc, Cardinal.mk_nat]
    exact Cardinal.nat_power_aleph0 hn
  apply Classical.choice
  apply Cardinal.lift_mk_eq'.mp
  simpa only [Cardinal.lift_uzero] using (size 2 le_rfl).trans (size 3 (by decide)).symm

structure Model where
  left₀ : Stream 2
  left₁ : Stream 2
  mid : Stream 3
  right₀ : Stream 3
  right₁ : Stream 3

def lowMap (e : Stream 2 ≃ Stream 3) (x : Model) :
    (ℕ → Vec (ZMod 2)) × (Stream 3 × Stream 3) :=
  (fun n => ![e.symm x.mid n, x.left₀ n, x.left₁ n], x.right₀, x.right₁)

def highMap (x : Model) : ℕ → Vec (ZMod 3) :=
  fun n => ![x.mid n, x.right₀ n, x.right₁ n]

theorem lowMap_surj (e : Stream 2 ≃ Stream 3) : Function.Surjective (lowMap e) := by
  rintro ⟨u, v, w⟩
  refine ⟨⟨fun n => u n 1, fun n => u n 2, e (fun n => u n 0), v, w⟩, Prod.ext ?_ rfl⟩
  funext n j
  fin_cases j <;> simp [lowMap]

theorem highMap_surj : Function.Surjective highMap := by
  intro u
  refine ⟨⟨0, 0, fun n => u n 0, fun n => u n 1, fun n => u n 2⟩, ?_⟩
  funext n j
  fin_cases j <;> rfl

def lower (e : Stream 2 ≃ Stream 3) : Rep (Plane (ZMod 2)) Model :=
  (((fieldRep (ZMod 2)).power ℕ).withEq (Stream 3 × Stream 3)).pull (lowMap e) (lowMap_surj e)

def upper : Rep (Plane (ZMod 3)) Model :=
  ((fieldRep (ZMod 3)).power ℕ).pull highMap highMap_surj

theorem lower_rel (e : Stream 2 ≃ Stream 3) (U : Plane (ZMod 2)) (x y : Model) :
    ((lower e).F U).r x y ↔
      (∀ n, (lowMap e y).1 n - (lowMap e x).1 n ∈ U) ∧
      (x.right₀, x.right₁) = (y.right₀, y.right₁) := Iff.rfl

theorem upper_rel (U : Plane (ZMod 3)) (x y : Model) :
    (upper.F U).r x y ↔ ∀ n, highMap y n - highMap x n ∈ U := Iff.rfl

theorem lower_top_rel (e : Stream 2 ≃ Stream 3) (x y : Model) :
    ((lower e).F ⊤).r x y ↔ x.right₀ = y.right₀ ∧ x.right₁ = y.right₁ := by
  simp [lower_rel, Prod.mk.injEq]

theorem lower_cp_rel (e : Stream 2 ≃ Stream 3) (x y : Model) :
    ((lower e).F (cp (ZMod 2) 0)).r x y ↔
      x.mid = y.mid ∧ x.right₀ = y.right₀ ∧ x.right₁ = y.right₁ := by
  rw [lower_rel, Prod.mk.injEq]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h
    apply e.symm.injective
    funext n
    have h' : e.symm y.mid n - e.symm x.mid n = 0 := h n
    exact (sub_eq_zero.mp h').symm
  · intro h n
    change e.symm y.mid n - e.symm x.mid n = 0
    rw [h, sub_self]

theorem upper_bot_rel (x y : Model) :
    (upper.F ⊥).r x y ↔ x.mid = y.mid ∧ x.right₀ = y.right₀ ∧ x.right₁ = y.right₁ := by
  simp only [upper_rel, Submodule.mem_bot, sub_eq_zero]
  constructor
  · intro h
    exact ⟨funext fun n => (congrFun (h n) 0).symm,
      funext fun n => (congrFun (h n) 1).symm,
      funext fun n => (congrFun (h n) 2).symm⟩
  · rintro ⟨hm, h₀, h₁⟩ n
    funext j
    fin_cases j <;> simp [highMap, hm, h₀, h₁]

theorem upper_ax_rel (x y : Model) :
    (upper.F (ax (ZMod 3) 0)).r x y ↔ x.right₀ = y.right₀ ∧ x.right₁ = y.right₁ := by
  simp only [upper_rel, mem_ax]
  constructor
  · intro h
    have h₀ (n : ℕ) : y.right₀ n - x.right₀ n = 0 := h n 1 (by decide)
    have h₁ (n : ℕ) : y.right₁ n - x.right₁ n = 0 := h n 2 (by decide)
    exact ⟨funext fun n => (sub_eq_zero.mp (h₀ n)).symm,
      funext fun n => (sub_eq_zero.mp (h₁ n)).symm⟩
  · rintro ⟨h₀, h₁⟩ n j hj
    fin_cases j
    · exact (hj rfl).elim
    · change y.right₀ n - x.right₀ n = 0
      rw [h₀, sub_self]
    · change y.right₁ n - x.right₁ n = 0
      rw [h₁, sub_self]

theorem lower_cp_eq (e : Stream 2 ≃ Stream 3) :
    (lower e).F (cp (ZMod 2) 0) = upper.F ⊥ :=
  Setoid.ext fun x y => (lower_cp_rel e x y).trans (upper_bot_rel x y).symm

theorem lower_top_eq (e : Stream 2 ≃ Stream 3) :
    (lower e).F ⊤ = upper.F (ax (ZMod 3) 0) :=
  Setoid.ext fun x y => (lower_top_rel e x y).trans (upper_ax_rel x y).symm

theorem lower_edge (e : Stream 2 ≃ Stream 3) : (lower e).F (cp (ZMod 2) 0) ≠ (lower e).F ⊤ := by
  intro h
  let x : Model := ⟨0, 0, 0, 0, 0⟩
  let y : Model := ⟨0, 0, 1, 0, 0⟩
  have he : ((lower e).F (cp (ZMod 2) 0)).r x y := by
    rw [h, lower_top_rel]
    exact ⟨rfl, rfl⟩
  exact zero_ne_one (congrFun ((lower_cp_rel e x y).mp he).1 0)

end Mo461875

open OMA.S_mo_461875

namespace Mo461875

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- The shared upper class modulo the shared lower relation has incompatible parities. -/
theorem parityConflict {B : Type} [Finite B]
    (P : Rep (Plane (ZMod 2)) B) (Q : Rep (Plane (ZMod 3)) B)
    (h₀ : P.F (cp (ZMod 2) 0) = Q.F ⊥) (h₁ : P.F ⊤ = Q.F (ax (ZMod 3) 0))
    (hs : P.F (cp (ZMod 2) 0) ≠ P.F ⊤) : False := by
  classical
  obtain ⟨x, y, hxy, hnxy⟩ :
      ∃ x y, (P.F ⊤).r x y ∧ ¬ (P.F (cp (ZMod 2) 0)).r x y := by
    by_contra! h
    exact hs (le_antisymm (P.mono le_top) (fun {x y} => h x y))
  let P' := P.restrict x
  let Q' := Q.restrict x
  let xP : Rep.Class (P.F ⊤) x := ⟨x, (P.F ⊤).refl' x⟩
  let yP : Rep.Class (P.F ⊤) x := ⟨y, hxy⟩
  let xQ : Rep.Class (Q.F ⊤) x := ⟨x, (Q.F ⊤).refl' x⟩
  let oP := Quotient.mk (P'.F ⊥) xP
  let oQ := Quotient.mk (Q'.F ⊥) xQ
  have hbP := P'.collapse_bot
  have hbQ := Q'.collapse_bot
  have htP := P'.collapse_top (P.restrict_top x)
  have htQ := Q'.collapse_top (Q.restrict_top x)
  let wP := fieldFrame (ZMod 2)
  let wQ := fieldFrame (ZMod 3)
  let eP : Quotient (P'.collapse.F wP.S) ≃ Quotient (P'.F (cp (ZMod 2) 0)) :=
    ((wP.axisSum P'.collapse hbP htP oP 0).symm.trans
      (wP.axisQuot P'.collapse hbP htP oP 0)).trans (P'.collapseQuotEquiv (cp (ZMod 2) 0))
  let eShared : Quotient ((Q.F ⊥).comap
      (Subtype.val : Rep.Class (Q.F (ax (ZMod 3) 0)) x → B)) ≃
        Quotient (P'.F (cp (ZMod 2) 0)) := by
    change _ ≃ Quotient ((P.F (cp (ZMod 2) 0)).comap
      (Subtype.val : Rep.Class (P.F ⊤) x → B))
    rw [h₀, h₁]
  let eQ : Quotient (Q'.collapse.F wQ.S) ≃ Quotient (P'.F (cp (ZMod 2) 0)) :=
    (wQ.axisSum Q'.collapse hbQ htQ oQ 0).symm.trans
      ((collapseClassEquiv Q' (ax (ZMod 3) 0) xQ).trans
        ((restrictClassEquiv (Q.F ⊥) (Q.F (ax (ZMod 3) 0)) (Q.F ⊤) (Q.mono le_top) x).trans
          eShared))
  have hne : Quotient.mk (P'.F (cp (ZMod 2) 0)) xP ≠
      Quotient.mk (P'.F (cp (ZMod 2) 0)) yP := by
    intro h
    have hh : (P'.F (cp (ZMod 2) 0)).r xP yP := Quotient.exact h
    exact hnxy hh
  have hN : Nontrivial (Quotient (P'.collapse.F wP.S)) :=
    nontrivial_of_ne _ _ (eP.symm.injective.ne hne)
  have hEven := (wP.parity P'.collapse hbP htP oP).1 diag_two hN
  have hOdd := (wQ.parity Q'.collapse hbQ htQ oQ).2 diag_three
  have hc := (Nat.card_congr eP).trans (Nat.card_congr eQ).symm
  rw [hc, hOdd] at hEven
  exact (by decide : (1 : ℕ) ≠ 0) hEven

end Mo461875

open Mo461875

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_461875.main) := by
  classical
  intro H
  let p := lower streamEquiv
  let c := cp (ZMod 2) 0
  let a := ax (ZMod 3) 0
  have h₀ : p.F c = upper.F ⊥ := lower_cp_eq streamEquiv
  have h₁ : p.F ⊤ = upper.F a := lower_top_eq streamEquiv
  have hc l : ¬ l ≤ c → l ⊔ c = ⊤ := sup_cp_of_not_le (ZMod 2) 0 l
  have ha m : ¬ a ≤ m → a ⊓ m = ⊥ := inf_ax_of_not_le (ZMod 3) 0 m
  let L := glued p upper c a h₀ h₁ hc ha
  let : Finite (Plane (ZMod 2)) := finite_plane (ZMod 2)
  let : Finite (Plane (ZMod 3)) := finite_plane (ZMod 3)
  let : Finite L := finite_glued p upper c a h₀ h₁ hc ha
  obtain ⟨B, hB, φ, hφ⟩ :=
    H L ⟨Model, fun l => l.1, linear_glued p upper c a h₀ h₁ hc ha⟩
  let : Finite B := hB
  let f := glueLeft p upper c a h₀ h₁ hc ha
  let g := glueRight p upper c a h₀ h₁ hc ha
  have hf₀ : f c = g ⊥ := Subtype.ext h₀
  have hf₁ : f ⊤ = g a := Subtype.ext h₁
  let R := Rep.ofLinear hφ
  apply parityConflict (R.comp f) (R.comp g) (congrArg φ hf₀) (congrArg φ hf₁)
  intro h
  have he : f c = f ⊤ := hφ.1 h
  exact lower_edge streamEquiv (congrArg Subtype.val he)
