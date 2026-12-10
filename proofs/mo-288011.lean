import OMAStatements.S_mo_288011

open OMA.S_mo_288011
open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace OMA.P_mo_288011

inductive APSet : Type 1
  | atom : ℕ → APSet
  | mk : (α : Type 0) → (α → APSet) → APSet

def APSet.equivAtom (m : ℕ) : APSet → Prop
  | .atom n => m = n
  | .mk β B => Nonempty β ∧ ∀ b, APSet.equivAtom m (B b)

def APSet.Equiv : APSet → APSet → Prop
  | .atom m, y => APSet.equivAtom m y
  | .mk α A, .atom n => Nonempty α ∧ ∀ a, APSet.Equiv (A a) (.atom n)
  | .mk α A, .mk β B =>
      (∀ a, ∃ b, APSet.Equiv (A a) (B b)) ∧ (∀ b, ∃ a, APSet.Equiv (A a) (B b))

lemma APSet.Equiv.refl : ∀ x : APSet, APSet.Equiv x x
  | .atom _ => rfl
  | .mk _ A => ⟨fun a => ⟨a, APSet.Equiv.refl (A a)⟩, fun a => ⟨a, APSet.Equiv.refl (A a)⟩⟩

lemma APSet.Equiv.symm {x y : APSet} (h : APSet.Equiv x y) : APSet.Equiv y x := by
  induction x generalizing y with
  | atom m =>
      induction y with
      | atom n => exact Eq.symm h
      | mk β B ih => exact ⟨h.1, fun b => ih b (h.2 b)⟩
  | mk α A ih =>
      cases y with
      | atom n => exact ⟨h.1, fun a => ih a (h.2 a)⟩
      | mk β B =>
          exact ⟨fun b => let ⟨a, ha⟩ := h.2 b; ⟨a, ih a ha⟩,
            fun a => let ⟨b, hb⟩ := h.1 a; ⟨b, ih a hb⟩⟩

lemma APSet.Equiv.trans {x y z : APSet} (h1 : APSet.Equiv x y) (h2 : APSet.Equiv y z) :
    APSet.Equiv x z := by
  induction x generalizing y z with
  | atom m =>
      induction y generalizing z with
      | atom n =>
          cases z with
          | atom k => exact Eq.trans h1 h2
          | mk γ C =>
              have heq : m = n := h1
              subst heq
              exact h2
      | mk β B ih =>
          obtain ⟨⟨b⟩, h1B⟩ := h1
          cases z with
          | atom k => exact ih b (h1B b) (h2.2 b)
          | mk γ C =>
              obtain ⟨c₀, _⟩ := h2.1 b
              refine ⟨⟨c₀⟩, fun c => ?_⟩
              obtain ⟨b', hb'⟩ := h2.2 c
              exact ih b' (h1B b') hb'
  | mk α A ih =>
      cases y with
      | atom n =>
          cases z with
          | atom k =>
              have heq : n = k := h2
              subst heq
              exact h1
          | mk γ C =>
              obtain ⟨⟨a₀⟩, h1A⟩ := h1
              obtain ⟨⟨c₀⟩, h2C⟩ := h2
              exact ⟨fun a => ⟨c₀, ih a (h1A a) (h2C c₀)⟩,
                fun c => ⟨a₀, ih a₀ (h1A a₀) (h2C c)⟩⟩
      | mk β B =>
          cases z with
          | atom k =>
              obtain ⟨⟨b⟩, h2B⟩ := h2
              obtain ⟨a₀, _⟩ := h1.2 b
              refine ⟨⟨a₀⟩, fun a => ?_⟩
              obtain ⟨b', hb'⟩ := h1.1 a
              exact ih a hb' (h2B b')
          | mk γ C =>
              exact ⟨fun a => let ⟨b, hb⟩ := h1.1 a; let ⟨c, hc⟩ := h2.1 b; ⟨c, ih a hb hc⟩,
                fun c => let ⟨b, hb⟩ := h2.2 c; let ⟨a, ha⟩ := h1.2 b; ⟨a, ih a ha hb⟩⟩

def APSet.setoid : Setoid APSet where
  r := APSet.Equiv
  iseqv := ⟨APSet.Equiv.refl, APSet.Equiv.symm, APSet.Equiv.trans⟩

def ASet : Type 1 := Quotient APSet.setoid

def APSet.Mem (x : APSet) : APSet → Prop
  | .atom n => APSet.Equiv x (.atom n)
  | .mk _ B => ∃ b, APSet.Equiv x (B b)

lemma APSet.Mem.congr_left {x₁ x₂ y : APSet} (hx : APSet.Equiv x₁ x₂) (h : APSet.Mem x₁ y) :
    APSet.Mem x₂ y := by
  cases y with
  | atom n => exact hx.symm.trans h
  | mk _ B =>
      obtain ⟨b, hb⟩ := h
      exact ⟨b, hx.symm.trans hb⟩

lemma APSet.Mem.congr_right {x y₁ y₂ : APSet} (hy : APSet.Equiv y₁ y₂) (h : APSet.Mem x y₁) :
    APSet.Mem x y₂ := by
  cases y₁ with
  | atom m =>
      cases y₂ with
      | atom n => exact h.trans hy
      | mk _ B =>
          obtain ⟨⟨b⟩, hb⟩ := hy
          exact ⟨b, h.trans (hb b)⟩
  | mk _ A =>
      obtain ⟨a, ha⟩ := h
      cases y₂ with
      | atom n =>
          obtain ⟨_, hA⟩ := hy
          exact ha.trans (hA a)
      | mk _ B =>
          obtain ⟨h1, _⟩ := hy
          obtain ⟨b, hb⟩ := h1 a
          exact ⟨b, ha.trans hb⟩

lemma APSet.Equiv.of_mem_iff {x y : APSet} (h : ∀ z, APSet.Mem z x ↔ APSet.Mem z y) :
    APSet.Equiv x y := by
  cases x with
  | atom m =>
      cases y with
      | atom n => exact (h (.atom m)).mp (APSet.Equiv.refl _)
      | mk _ B =>
          obtain ⟨b₀, _⟩ := (h (.atom m)).mp (APSet.Equiv.refl _)
          refine ⟨⟨b₀⟩, fun b => ?_⟩
          have hb : APSet.Mem (B b) (.atom m) := (h (B b)).mpr ⟨b, APSet.Equiv.refl _⟩
          exact hb.symm
  | mk _ A =>
      cases y with
      | atom n =>
          obtain ⟨a₀, _⟩ := (h (.atom n)).mpr (APSet.Equiv.refl _)
          refine ⟨⟨a₀⟩, fun a => ?_⟩
          exact (h (A a)).mp ⟨a, APSet.Equiv.refl _⟩
      | mk _ B =>
          refine ⟨fun a => (h (A a)).mp ⟨a, APSet.Equiv.refl _⟩, fun b => ?_⟩
          obtain ⟨a, ha⟩ := (h (B b)).mpr ⟨b, APSet.Equiv.refl _⟩
          exact ⟨a, ha.symm⟩

def ASet.mem : ASet → ASet → Prop :=
  Quotient.lift₂ APSet.Mem fun _ _ _ _ hx hy =>
    propext ⟨fun h => (h.congr_left hx).congr_right hy,
      fun h => (h.congr_left hx.symm).congr_right hy.symm⟩

lemma ASet.ext {x y : ASet} (h : ∀ z, ASet.mem z x ↔ ASet.mem z y) : x = y := by
  induction x using Quotient.ind with
  | _ x =>
      induction y using Quotient.ind with
      | _ y =>
          apply Quotient.sound
          exact APSet.Equiv.of_mem_iff fun z => h (Quotient.mk APSet.setoid z)

def ASet.atom (n : ℕ) : ASet := Quotient.mk APSet.setoid (.atom n)

lemma ASet.atom_inj {m n : ℕ} (h : ASet.atom m = ASet.atom n) : m = n :=
  Quotient.exact h

lemma ASet.mem_atom {x : ASet} {n : ℕ} : ASet.mem x (ASet.atom n) ↔ x = ASet.atom n := by
  induction x using Quotient.ind with
  | _ x =>
      constructor
      · intro h; exact Quotient.sound h
      · intro h; exact Quotient.exact h

def APSet.act (π : Equiv.Perm ℕ) : APSet → APSet
  | .atom n => .atom (π n)
  | .mk α A => .mk α (fun a => APSet.act π (A a))

lemma APSet.act_one : ∀ x : APSet, APSet.act 1 x = x
  | .atom _ => rfl
  | .mk α A => by
      simp only [APSet.act]
      congr
      funext a
      exact APSet.act_one (A a)

lemma APSet.act_mul (π₁ π₂ : Equiv.Perm ℕ) : ∀ x : APSet,
    APSet.act (π₁ * π₂) x = APSet.act π₁ (APSet.act π₂ x)
  | .atom _ => rfl
  | .mk α A => by
      simp only [APSet.act]
      congr
      funext a
      exact APSet.act_mul π₁ π₂ (A a)

lemma APSet.act_equiv (π : Equiv.Perm ℕ) {x y : APSet} (h : APSet.Equiv x y) :
    APSet.Equiv (APSet.act π x) (APSet.act π y) := by
  induction x generalizing y with
  | atom m =>
      induction y with
      | atom n => exact congrArg π h
      | mk β B ih => exact ⟨h.1, fun b => ih b (h.2 b)⟩
  | mk α A ih =>
      cases y with
      | atom n => exact ⟨h.1, fun a => ih a (h.2 a)⟩
      | mk β B =>
          exact ⟨fun a => let ⟨b, hb⟩ := h.1 a; ⟨b, ih a hb⟩,
            fun b => let ⟨a, ha⟩ := h.2 b; ⟨a, ih a ha⟩⟩

def ASet.act (π : Equiv.Perm ℕ) : ASet → ASet :=
  Quotient.lift (fun x => Quotient.mk APSet.setoid (APSet.act π x)) fun _ _ h =>
    Quotient.sound (APSet.act_equiv π h)

@[simp]
lemma ASet.act_one (x : ASet) : ASet.act 1 x = x := by
  induction x using Quotient.ind with
  | _ x => exact congrArg (Quotient.mk APSet.setoid) (APSet.act_one x)

lemma ASet.act_mul (π₁ π₂ : Equiv.Perm ℕ) (x : ASet) :
    ASet.act (π₁ * π₂) x = ASet.act π₁ (ASet.act π₂ x) := by
  induction x using Quotient.ind with
  | _ x => exact congrArg (Quotient.mk APSet.setoid) (APSet.act_mul π₁ π₂ x)

@[simp]
lemma ASet.act_inv_act (π : Equiv.Perm ℕ) (x : ASet) :
    ASet.act π⁻¹ (ASet.act π x) = x := by
  rw [← ASet.act_mul, inv_mul_cancel, ASet.act_one]

@[simp]
lemma ASet.act_act_inv (π : Equiv.Perm ℕ) (x : ASet) :
    ASet.act π (ASet.act π⁻¹ x) = x := by
  rw [← ASet.act_mul, mul_inv_cancel, ASet.act_one]

lemma ASet.act_atom (π : Equiv.Perm ℕ) (n : ℕ) :
    ASet.act π (ASet.atom n) = ASet.atom (π n) := rfl

lemma APSet.mem_act (π : Equiv.Perm ℕ) {x y : APSet} (h : APSet.Mem x y) :
    APSet.Mem (APSet.act π x) (APSet.act π y) := by
  cases y with
  | atom n => exact APSet.act_equiv π h
  | mk _ B =>
      obtain ⟨b, hb⟩ := h
      exact ⟨b, APSet.act_equiv π hb⟩

lemma ASet.mem_act_iff (π : Equiv.Perm ℕ) (x y : ASet) :
    ASet.mem (ASet.act π x) (ASet.act π y) ↔ ASet.mem x y := by
  constructor
  · intro h
    have h' : ASet.mem (ASet.act π⁻¹ (ASet.act π x)) (ASet.act π⁻¹ (ASet.act π y)) := by
      induction x using Quotient.ind with
      | _ x =>
          induction y using Quotient.ind with
          | _ y => exact APSet.mem_act π⁻¹ h
    rwa [← ASet.act_mul, ← ASet.act_mul, inv_mul_cancel, ASet.act_one, ASet.act_one] at h'
  · intro h
    induction x using Quotient.ind with
    | _ x =>
        induction y using Quotient.ind with
        | _ y => exact APSet.mem_act π h

lemma ASet.mem_act_right (π : Equiv.Perm ℕ) (x y : ASet) :
    ASet.mem x (ASet.act π y) ↔ ASet.mem (ASet.act π⁻¹ x) y := by
  rw [← ASet.mem_act_iff π (ASet.act π⁻¹ x) y, ← ASet.act_mul, mul_inv_cancel, ASet.act_one]

def HasSupport (E : Finset ℕ) (x : ASet) : Prop :=
  ∀ π : Equiv.Perm ℕ, (∀ n ∈ E, π n = n) → ASet.act π x = x

def Symmetric (x : ASet) : Prop :=
  ∃ E : Finset ℕ, HasSupport E x

lemma HasSupport.act {E : Finset ℕ} {x : ASet} (hE : HasSupport E x) (π : Equiv.Perm ℕ) :
    HasSupport (E.map π.toEmbedding) (ASet.act π x) := by
  intro σ hσ
  have hconj : ∀ n ∈ E, (π⁻¹ * σ * π) n = n := by
    intro n hn
    have h1 : σ (π n) = π n := hσ (π n) (Finset.mem_map.mpr ⟨n, hn, rfl⟩)
    simp only [Equiv.Perm.mul_apply, h1]
    exact π.symm_apply_apply n
  have hx := hE (π⁻¹ * σ * π) hconj
  calc
    ASet.act σ (ASet.act π x) = ASet.act (π * (π⁻¹ * σ * π)) x := by
      rw [← ASet.act_mul]
      congr 1
      group
    _ = ASet.act π (ASet.act (π⁻¹ * σ * π) x) := ASet.act_mul _ _ _
    _ = ASet.act π x := by rw [hx]

lemma Symmetric.act {x : ASet} (hx : Symmetric x) (π : Equiv.Perm ℕ) :
    Symmetric (ASet.act π x) :=
  let ⟨E, hE⟩ := hx
  ⟨E.map π.toEmbedding, hE.act π⟩

lemma Symmetric.atom (n : ℕ) : Symmetric (ASet.atom n) := by
  refine ⟨{n}, fun π hπ => ?_⟩
  rw [ASet.act_atom, hπ n (Finset.mem_singleton_self n)]

def APSet.IsHS : APSet → Prop
  | .atom _ => True
  | .mk α A => Symmetric (Quotient.mk APSet.setoid (.mk α A)) ∧ ∀ a, APSet.IsHS (A a)

lemma APSet.IsHS.congr {x y : APSet} (h : APSet.Equiv x y) (hx : APSet.IsHS x) : APSet.IsHS y := by
  induction x generalizing y with
  | atom m =>
      induction y with
      | atom n => trivial
      | mk β B ih =>
          have heq : Quotient.mk APSet.setoid (.mk β B) = ASet.atom m := (Quotient.sound h).symm
          exact ⟨heq ▸ Symmetric.atom m, fun b => ih b (h.2 b)⟩
  | mk α A ih =>
      cases y with
      | atom n => trivial
      | mk β B =>
          have heq : Quotient.mk APSet.setoid (.mk β B) = Quotient.mk APSet.setoid (.mk α A) :=
            (Quotient.sound h).symm
          refine ⟨heq ▸ hx.1, fun b => ?_⟩
          obtain ⟨a, ha⟩ := h.2 b
          exact ih a ha (hx.2 a)

def ASet.HS : ASet → Prop :=
  Quotient.lift APSet.IsHS fun _ _ h => propext ⟨APSet.IsHS.congr h, APSet.IsHS.congr h.symm⟩

lemma ASet.HS_atom (n : ℕ) : ASet.HS (ASet.atom n) := trivial

lemma ASet.HS_iff {x : ASet} : ASet.HS x ↔ Symmetric x ∧ ∀ y, ASet.mem y x → ASet.HS y := by
  induction x using Quotient.ind with
  | _ x =>
      cases x with
      | atom n =>
          constructor
          · intro _
            refine ⟨Symmetric.atom n, fun y hy => ?_⟩
            rw [ASet.mem_atom.mp hy]
            exact ASet.HS_atom n
          · intro _; trivial
      | mk α A =>
          constructor
          · rintro ⟨hsym, hA⟩
            refine ⟨hsym, fun y hy => ?_⟩
            induction y using Quotient.ind with
            | _ y =>
                obtain ⟨a, ha⟩ := hy
                exact APSet.IsHS.congr ha.symm (hA a)
          · rintro ⟨hsym, hy⟩
            refine ⟨hsym, fun a => hy (Quotient.mk APSet.setoid (A a)) ⟨a, APSet.Equiv.refl _⟩⟩

lemma APSet.IsHS.act (π : Equiv.Perm ℕ) : ∀ {x : APSet}, APSet.IsHS x → APSet.IsHS (APSet.act π x)
  | .atom _, _ => trivial
  | .mk α A, ⟨hsym, hA⟩ =>
      ⟨hsym.act π, fun a => APSet.IsHS.act π (hA a)⟩

lemma ASet.HS_act {π : Equiv.Perm ℕ} {x : ASet} (hx : ASet.HS x) : ASet.HS (ASet.act π x) := by
  induction x using Quotient.ind with
  | _ x => exact APSet.IsHS.act π hx

def APSet.dom : APSet → Type 0
  | .atom _ => PUnit
  | .mk α _ => α

def APSet.elem : (x : APSet) → x.dom → APSet
  | .atom n, _ => .atom n
  | .mk _ A, a => A a

lemma APSet.mem_iff_exists_elem (z x : APSet) :
    APSet.Mem z x ↔ ∃ a : x.dom, APSet.Equiv z (x.elem a) := by
  cases x with
  | atom n =>
      constructor
      · intro h; exact ⟨PUnit.unit, h⟩
      · rintro ⟨_, h⟩; exact h
  | mk _ A => rfl

lemma ASet.exists_sep (x : ASet) (P : ASet → Prop) :
    ∃ y : ASet, ∀ z : ASet, ASet.mem z y ↔ ASet.mem z x ∧ P z := by
  induction x using Quotient.ind with
  | _ x =>
      refine ⟨Quotient.mk APSet.setoid (.mk {a : x.dom // P (Quotient.mk APSet.setoid (x.elem a))}
        (fun a => x.elem a.1)), fun z => ?_⟩
      induction z using Quotient.ind with
      | _ z =>
          constructor
          · rintro ⟨⟨a, ha⟩, hz⟩
            have heq : Quotient.mk APSet.setoid z = Quotient.mk APSet.setoid (x.elem a) :=
              Quotient.sound hz
            exact ⟨(APSet.mem_iff_exists_elem z x).mpr ⟨a, hz⟩, heq ▸ ha⟩
          · rintro ⟨hz, hPz⟩
            obtain ⟨a, ha⟩ := (APSet.mem_iff_exists_elem z x).mp hz
            have heq : Quotient.mk APSet.setoid z = Quotient.mk APSet.setoid (x.elem a) :=
              Quotient.sound ha
            exact ⟨⟨a, heq ▸ hPz⟩, ha⟩

lemma ASet.exists_empty : ∃ e : ASet, ∀ z : ASet, ¬ ASet.mem z e := by
  refine ⟨Quotient.mk APSet.setoid (.mk PEmpty PEmpty.elim), fun z hz => ?_⟩
  induction z using Quotient.ind with
  | _ z =>
      obtain ⟨a, _⟩ := hz
      exact PEmpty.elim a

lemma ASet.exists_pair (x y : ASet) : ∃ p : ASet, ∀ z : ASet, ASet.mem z p ↔ z = x ∨ z = y := by
  induction x using Quotient.ind with
  | _ x =>
      induction y using Quotient.ind with
      | _ y =>
          refine ⟨Quotient.mk APSet.setoid (.mk Bool (fun b => if b then x else y)), fun z => ?_⟩
          induction z using Quotient.ind with
          | _ z =>
              constructor
              · rintro ⟨b, hb⟩
                cases b
                · exact Or.inr (Quotient.sound hb)
                · exact Or.inl (Quotient.sound hb)
              · rintro (h | h)
                · exact ⟨true, Quotient.exact h⟩
                · exact ⟨false, Quotient.exact h⟩

lemma ASet.exists_sUnion (x : ASet) :
    ∃ u : ASet, ∀ z : ASet, ASet.mem z u ↔ ∃ y : ASet, ASet.mem y x ∧ ASet.mem z y := by
  induction x using Quotient.ind with
  | _ x =>
      refine ⟨Quotient.mk APSet.setoid (.mk (Σ a : x.dom, (x.elem a).dom)
        (fun p => (x.elem p.1).elem p.2)), fun z => ?_⟩
      induction z using Quotient.ind with
      | _ z =>
          constructor
          · rintro ⟨⟨a, b⟩, hz⟩
            exact ⟨Quotient.mk APSet.setoid (x.elem a),
              (APSet.mem_iff_exists_elem (x.elem a) x).mpr ⟨a, APSet.Equiv.refl _⟩,
              (APSet.mem_iff_exists_elem z (x.elem a)).mpr ⟨b, hz⟩⟩
          · rintro ⟨y, hyx, hzy⟩
            induction y using Quotient.ind with
            | _ y =>
                obtain ⟨a, ha⟩ := (APSet.mem_iff_exists_elem y x).mp hyx
                have hza : APSet.Mem z (x.elem a) := hzy.congr_right ha
                obtain ⟨b, hb⟩ := (APSet.mem_iff_exists_elem z (x.elem a)).mp hza
                exact ⟨⟨a, b⟩, hb⟩

lemma ASet.exists_powersetM (x : ASet) :
    ∃ p : ASet, ∀ y : ASet, ASet.mem y p ↔ ASet.HS y ∧ ∀ z : ASet, ASet.mem z y → ASet.mem z x := by
  induction x using Quotient.ind with
  | _ x =>
      let sub (S : x.dom → Prop) : APSet := .mk {a : x.dom // S a} (fun a => x.elem a.1)
      refine ⟨Quotient.mk APSet.setoid (.mk {S : x.dom → Prop // APSet.IsHS (sub S)}
        (fun S => sub S.1)), fun y => ?_⟩
      constructor
      · intro hy
        induction y using Quotient.ind with
        | _ y =>
            obtain ⟨⟨S, hS⟩, hyS⟩ := hy
            refine ⟨APSet.IsHS.congr hyS.symm hS, fun z hz => ?_⟩
            induction z using Quotient.ind with
            | _ z =>
                have hzS : APSet.Mem z (sub S) := hz.congr_right hyS
                obtain ⟨⟨a, _⟩, hza⟩ := hzS
                exact (APSet.mem_iff_exists_elem z x).mpr ⟨a, hza⟩
      · rintro ⟨hHS, hsub⟩
        let S : x.dom → Prop := fun a => ASet.mem (Quotient.mk APSet.setoid (x.elem a)) y
        have hy_eq : y = Quotient.mk APSet.setoid (sub S) := by
          apply ASet.ext
          intro z
          induction z using Quotient.ind with
          | _ z =>
              constructor
              · intro hzy
                have hzx := hsub (Quotient.mk APSet.setoid z) hzy
                obtain ⟨a, ha⟩ := (APSet.mem_iff_exists_elem z x).mp hzx
                have hSa : S a := by
                  have : Quotient.mk APSet.setoid z = Quotient.mk APSet.setoid (x.elem a) :=
                    Quotient.sound ha
                  change ASet.mem (Quotient.mk APSet.setoid (x.elem a)) y
                  rwa [← this]
                exact ⟨⟨a, hSa⟩, ha⟩
              · rintro ⟨⟨a, hSa⟩, hza⟩
                have : Quotient.mk APSet.setoid z = Quotient.mk APSet.setoid (x.elem a) :=
                  Quotient.sound hza
                exact this.symm ▸ hSa
        have hHS_sub : APSet.IsHS (sub S) := by
          have : ASet.HS (Quotient.mk APSet.setoid (sub S)) := hy_eq ▸ hHS
          exact this
        rw [hy_eq]
        exact ⟨⟨S, hHS_sub⟩, APSet.Equiv.refl _⟩

def APSet.insert (x y : APSet) : APSet :=
  .mk (Option y.dom) (fun o => Option.casesOn o x (y.elem))

def APSet.vn : ℕ → APSet
  | 0 => .mk PEmpty PEmpty.elim
  | n + 1 => APSet.insert (APSet.vn n) (APSet.vn n)

lemma APSet.act_insert (π : Equiv.Perm ℕ) (x y : APSet) :
    APSet.Equiv (APSet.act π (APSet.insert x y)) (APSet.insert (APSet.act π x) (APSet.act π y)) := by
  cases y with
  | atom m =>
      simp only [APSet.insert, APSet.act, APSet.dom, APSet.elem, APSet.Equiv]
      refine ⟨fun o => ⟨o, ?_⟩, fun o => ⟨o, ?_⟩⟩ <;>
        cases o <;> exact APSet.Equiv.refl _
  | mk α A =>
      simp only [APSet.insert, APSet.act, APSet.dom, APSet.elem, APSet.Equiv]
      refine ⟨fun o => ⟨o, ?_⟩, fun o => ⟨o, ?_⟩⟩ <;>
        cases o <;> exact APSet.Equiv.refl _

lemma APSet.equiv_mk_mk {α β : Type 0} {A : α → APSet} {B : β → APSet} :
    APSet.Equiv (.mk α A) (.mk β B) ↔
      (∀ a, ∃ b, APSet.Equiv (A a) (B b)) ∧ (∀ b, ∃ a, APSet.Equiv (A a) (B b)) := Iff.rfl

lemma APSet.act_vn_equiv (π : Equiv.Perm ℕ) : ∀ n : ℕ, APSet.Equiv (APSet.act π (APSet.vn n)) (APSet.vn n)
  | 0 => APSet.equiv_mk_mk.mpr ⟨fun a => PEmpty.elim a, fun a => PEmpty.elim a⟩
  | n + 1 => by
      have ih := APSet.act_vn_equiv π n
      have h1 := APSet.act_insert π (APSet.vn n) (APSet.vn n)
      refine h1.trans ?_
      apply APSet.Equiv.of_mem_iff
      intro z
      constructor
      · rintro ⟨o, ho⟩
        cases o with
        | none => exact ⟨none, ho.trans ih⟩
        | some a =>
            have hmem : APSet.Mem z (APSet.act π (APSet.vn n)) :=
              (APSet.mem_iff_exists_elem z _).mpr ⟨a, ho⟩
            have hmem' : APSet.Mem z (APSet.vn n) := hmem.congr_right ih
            obtain ⟨b, hb⟩ := (APSet.mem_iff_exists_elem z _).mp hmem'
            exact ⟨some b, hb⟩
      · rintro ⟨o, ho⟩
        cases o with
        | none => exact ⟨none, ho.trans ih.symm⟩
        | some b =>
            have hmem : APSet.Mem z (APSet.vn n) :=
              (APSet.mem_iff_exists_elem z _).mpr ⟨b, ho⟩
            have hmem' : APSet.Mem z (APSet.act π (APSet.vn n)) := hmem.congr_right ih.symm
            obtain ⟨a, ha⟩ := (APSet.mem_iff_exists_elem z _).mp hmem'
            exact ⟨some a, ha⟩

lemma APSet.mem_vn_succ (z : APSet) (n : ℕ) :
    APSet.Mem z (APSet.vn (n + 1)) ↔ APSet.Mem z (APSet.vn n) ∨ APSet.Equiv z (APSet.vn n) := by
  dsimp only [APSet.vn, APSet.insert, APSet.Mem]
  constructor
  · rintro ⟨o, ho⟩
    cases o with
    | none => exact Or.inr ho
    | some a => exact Or.inl ((APSet.mem_iff_exists_elem z (APSet.vn n)).mpr ⟨a, ho⟩)
  · rintro (h | h)
    · obtain ⟨a, ha⟩ := (APSet.mem_iff_exists_elem z (APSet.vn n)).mp h
      exact ⟨some a, ha⟩
    · exact ⟨none, h⟩

def ASet.omega : ASet := Quotient.mk APSet.setoid (.mk ℕ APSet.vn)

lemma ASet.act_omega (π : Equiv.Perm ℕ) : ASet.act π ASet.omega = ASet.omega := by
  apply Quotient.sound
  exact APSet.equiv_mk_mk.mpr ⟨fun n => ⟨n, APSet.act_vn_equiv π n⟩, fun n => ⟨n, APSet.act_vn_equiv π n⟩⟩

lemma APSet.IsHS_vn : ∀ n : ℕ, APSet.IsHS (APSet.vn n)
  | 0 => by
      dsimp only [APSet.vn, APSet.IsHS]
      exact ⟨⟨∅, fun π _ => Quotient.sound (APSet.act_vn_equiv π 0)⟩, fun a => PEmpty.elim a⟩
  | n + 1 => by
      dsimp only [APSet.vn, APSet.insert, APSet.IsHS]
      refine ⟨⟨∅, fun π _ => Quotient.sound (APSet.act_vn_equiv π (n + 1))⟩, fun o => ?_⟩
      cases o with
      | none => exact APSet.IsHS_vn n
      | some a =>
          exact (ASet.HS_iff (x := Quotient.mk APSet.setoid (APSet.vn n))).mp (APSet.IsHS_vn n)
            |>.2 (Quotient.mk APSet.setoid ((APSet.vn n).elem a))
            ((APSet.mem_iff_exists_elem _ _).mpr ⟨a, APSet.Equiv.refl _⟩)

lemma ASet.HS_omega : ASet.HS ASet.omega :=
  ⟨⟨∅, fun π _ => ASet.act_omega π⟩, fun n => APSet.IsHS_vn n⟩

def ASet.atoms : ASet := Quotient.mk APSet.setoid (.mk ℕ .atom)

lemma ASet.mem_atoms (z : ASet) : ASet.mem z ASet.atoms ↔ ∃ n : ℕ, z = ASet.atom n := by
  induction z using Quotient.ind with
  | _ z =>
      constructor
      · rintro ⟨n, hn⟩; exact ⟨n, Quotient.sound hn⟩
      · rintro ⟨n, hn⟩; exact ⟨n, Quotient.exact hn⟩

lemma ASet.act_atoms (π : Equiv.Perm ℕ) : ASet.act π ASet.atoms = ASet.atoms := by
  apply Quotient.sound
  exact APSet.equiv_mk_mk.mpr
    ⟨fun n => ⟨π n, rfl⟩, fun n => ⟨π⁻¹ n, by simp [APSet.act, APSet.Equiv, APSet.equivAtom]⟩⟩

lemma ASet.HS_atoms : ASet.HS ASet.atoms :=
  ⟨⟨∅, fun π _ => ASet.act_atoms π⟩, fun _ => trivial⟩

abbrev M : Type 1 := { x : ASet // ASet.HS x }

instance : setLanguage.Structure M where
  funMap := fun f => Empty.elim f
  RelMap := fun r v =>
    match r with
    | .mem => ASet.mem (v 0).1 (v 1).1

instance : Nonempty M := ⟨⟨ASet.atom 0, ASet.HS_atom 0⟩⟩

def M.act (π : Equiv.Perm ℕ) (x : M) : M :=
  ⟨ASet.act π x.1, ASet.HS_act x.2⟩

@[simp]
lemma M.act_inv_act (π : Equiv.Perm ℕ) (x : M) : M.act π⁻¹ (M.act π x) = x :=
  Subtype.ext (ASet.act_inv_act π x.1)

@[simp]
lemma M.act_act_inv (π : Equiv.Perm ℕ) (x : M) : M.act π (M.act π⁻¹ x) = x :=
  Subtype.ext (ASet.act_act_inv π x.1)

lemma M.act_inv_eq_iff (π : Equiv.Perm ℕ) (x y : M) : M.act π⁻¹ x = y ↔ x = M.act π y :=
  ⟨fun h => by rw [← h, M.act_act_inv], fun h => by rw [h, M.act_inv_act]⟩

def M.actEquiv (π : Equiv.Perm ℕ) : M ≃[setLanguage] M where
  toFun := M.act π
  invFun := M.act π⁻¹
  left_inv := fun x => Subtype.ext (by simp [M.act, ← ASet.act_mul])
  right_inv := fun x => Subtype.ext (by simp [M.act, ← ASet.act_mul])
  map_fun' := fun f => Empty.elim f
  map_rel' := fun r v => by
    cases r
    exact ASet.mem_act_iff π (v 0).1 (v 1).1

lemma M.actEquiv_apply (π : Equiv.Perm ℕ) (x : M) : M.actEquiv π x = M.act π x := rfl

lemma M.mem_rel {v : Empty → M} {n : ℕ} {xs : Fin n → M} {x y : Fin n} :
    (member x y).Realize v xs ↔ ASet.mem (xs x).1 (xs y).1 := by
  simp only [member, Relations.boundedFormula₂, Relations.boundedFormula, BoundedFormula.Realize,
    Term.realize, Structure.RelMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Sum.elim_inr]

lemma M.equal_rel {v : Empty → M} {n : ℕ} {xs : Fin n → M} {x y : Fin n} :
    (equal x y).Realize v xs ↔ xs x = xs y := by
  simp [equal, BoundedFormula.Realize, Term.realize]

lemma M.subset_rel {v : Empty → M} {n : ℕ} {xs : Fin n → M} {a b : Fin n} :
    (subset a b).Realize v xs ↔ ∀ z : M, ASet.mem z.1 (xs a).1 → ASet.mem z.1 (xs b).1 := by
  simp [subset, BoundedFormula.realize_all, BoundedFormula.realize_imp, M.mem_rel]

lemma M.isEmpty_rel {v : Empty → M} {n : ℕ} {xs : Fin n → M} {a : Fin n} :
    (isEmpty a).Realize v xs ↔ ∀ z : M, ¬ ASet.mem z.1 (xs a).1 := by
  simp [isEmpty, BoundedFormula.realize_all, BoundedFormula.realize_not, M.mem_rel]

lemma M.unorderedPair_rel {v : Empty → M} {n : ℕ} {xs : Fin n → M} {p a b : Fin n} :
    (unorderedPair p a b).Realize v xs ↔
      ∀ z : M, ASet.mem z.1 (xs p).1 ↔ z = xs a ∨ z = xs b := by
  simp [unorderedPair, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_sup, M.mem_rel, M.equal_rel]

lemma M.successor_rel {v : Empty → M} {n : ℕ} {xs : Fin n → M} {b a : Fin n} :
    (successor b a).Realize v xs ↔
      ∀ z : M, ASet.mem z.1 (xs b).1 ↔ ASet.mem z.1 (xs a).1 ∨ z = xs a := by
  simp [successor, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_sup, M.mem_rel, M.equal_rel]

lemma M.hasMinimalMember_rel {v : Empty → M} {n : ℕ} {xs : Fin n → M} {s : Fin n} :
    (hasMinimalMember s).Realize v xs ↔
      ∃ m : M, ASet.mem m.1 (xs s).1 ∧ ∀ z : M, ASet.mem z.1 (xs s).1 → ¬ ASet.mem z.1 m.1 := by
  simp [hasMinimalMember, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_not, M.mem_rel]

lemma M.wellFoundedSet_rel {v : Empty → M} {n : ℕ} {xs : Fin n → M} {a : Fin n} :
    (wellFoundedSet a).Realize v xs ↔
      ∃ t : M, ASet.mem (xs a).1 t.1 ∧
        (∀ s : M, ASet.mem s.1 t.1 → ∀ z : M, ASet.mem z.1 s.1 → ASet.mem z.1 t.1) ∧
        (∀ s : M, (∀ z : M, ASet.mem z.1 s.1 → ASet.mem z.1 t.1) →
          (¬ ∀ z : M, ¬ ASet.mem z.1 s.1) →
          ∃ m : M, ASet.mem m.1 s.1 ∧ ∀ z : M, ASet.mem z.1 s.1 → ¬ ASet.mem z.1 m.1) := by
  simp only [wellFoundedSet, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_not,
    M.mem_rel, M.subset_rel, M.isEmpty_rel, M.hasMinimalMember_rel,
    Fin.snoc_last, Fin.snoc_castSucc, and_assoc, and_imp]

def M.IsGraphValue (f a b : M) : Prop :=
  ∃ p : M, ASet.mem p.1 f.1 ∧
    ∃ s t : M,
      (∀ z : M, ASet.mem z.1 s.1 ↔ z = a ∨ z = a) ∧
      (∀ z : M, ASet.mem z.1 t.1 ↔ z = a ∨ z = b) ∧
      (∀ z : M, ASet.mem z.1 p.1 ↔ z = s ∨ z = t)

lemma M.orderedPair_rel {v : Empty → M} {n : ℕ} {xs : Fin n → M} {p a b : Fin n} :
    (orderedPair p a b).Realize v xs ↔
      ∃ s t : M,
        (∀ z : M, ASet.mem z.1 s.1 ↔ z = xs a ∨ z = xs a) ∧
        (∀ z : M, ASet.mem z.1 t.1 ↔ z = xs a ∨ z = xs b) ∧
        (∀ z : M, ASet.mem z.1 (xs p).1 ↔ z = s ∨ z = t) := by
  simp only [orderedPair, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    M.unorderedPair_rel, Fin.snoc_last, Fin.snoc_castSucc, and_assoc]

lemma M.graphValue_rel {v : Empty → M} {n : ℕ} {xs : Fin n → M} {f a b : Fin n} :
    (graphValue f a b).Realize v xs ↔ M.IsGraphValue (xs f) (xs a) (xs b) := by
  simp [graphValue, M.IsGraphValue, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    M.mem_rel, M.orderedPair_rel]

lemma M.IsGraphValue.act {f a b : M} (h : M.IsGraphValue f a b) (π : Equiv.Perm ℕ) :
    M.IsGraphValue (M.act π f) (M.act π a) (M.act π b) := by
  obtain ⟨p, hpf, s, t, hs, ht, hp⟩ := h
  refine ⟨M.act π p, (ASet.mem_act_iff π p.1 f.1).mpr hpf, M.act π s, M.act π t, ?_, ?_, ?_⟩
  · intro z
    rw [M.act, ASet.mem_act_right]
    exact (hs (M.act π⁻¹ z)).trans (or_congr (M.act_inv_eq_iff π z a) (M.act_inv_eq_iff π z a))
  · intro z
    rw [M.act, ASet.mem_act_right]
    exact (ht (M.act π⁻¹ z)).trans (or_congr (M.act_inv_eq_iff π z a) (M.act_inv_eq_iff π z b))
  · intro z
    rw [M.act, ASet.mem_act_right]
    exact (hp (M.act π⁻¹ z)).trans (or_congr (M.act_inv_eq_iff π z s) (M.act_inv_eq_iff π z t))

lemma M.models_extensionality : M ⊨ extensionality := by
  simp only [Sentence.Realize, Formula.Realize, extensionality, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_iff, M.mem_rel, M.equal_rel]
  intro x y h
  apply Subtype.ext
  apply ASet.ext
  intro z
  constructor
  · intro hzx
    have hz : ASet.HS z := (ASet.HS_iff.mp x.2).2 z hzx
    exact (h ⟨z, hz⟩).mp hzx
  · intro hzy
    have hz : ASet.HS z := (ASet.HS_iff.mp y.2).2 z hzy
    exact (h ⟨z, hz⟩).mpr hzy

lemma M.models_emptySet : M ⊨ emptySet := by
  simp only [Sentence.Realize, Formula.Realize, emptySet, BoundedFormula.realize_ex, M.isEmpty_rel]
  obtain ⟨e, he⟩ := ASet.exists_empty
  have hHS : ASet.HS e := ASet.HS_iff.mpr
    ⟨⟨∅, fun π _ => ASet.ext fun z => by
        rw [ASet.mem_act_right]
        exact ⟨fun h => (he _ h).elim, fun h => (he _ h).elim⟩⟩,
     fun z hz => (he z hz).elim⟩
  exact ⟨⟨e, hHS⟩, fun z => he z.1⟩

lemma M.models_pairing : M ⊨ pairing := by
  simp only [Sentence.Realize, Formula.Realize, pairing, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, M.unorderedPair_rel]
  intro x y
  obtain ⟨p, hp⟩ := ASet.exists_pair x.1 y.1
  obtain ⟨Ex, hEx⟩ := (ASet.HS_iff.mp x.2).1
  obtain ⟨Ey, hEy⟩ := (ASet.HS_iff.mp y.2).1
  have hsym : Symmetric p := by
    refine ⟨Ex ∪ Ey, fun π hπ => ASet.ext fun z => ?_⟩
    have hx : ASet.act π x.1 = x.1 := hEx π fun n hn => hπ n (Finset.mem_union_left _ hn)
    have hy : ASet.act π y.1 = y.1 := hEy π fun n hn => hπ n (Finset.mem_union_right _ hn)
    rw [ASet.mem_act_right, hp, hp]
    constructor
    · rintro (h | h)
      · left; rw [← hx, ← h, ← ASet.act_mul, mul_inv_cancel, ASet.act_one]
      · right; rw [← hy, ← h, ← ASet.act_mul, mul_inv_cancel, ASet.act_one]
    · rintro (rfl | rfl)
      · left; have h := congrArg (ASet.act π⁻¹) hx; simpa using h.symm
      · right; have h := congrArg (ASet.act π⁻¹) hy; simpa using h.symm
  have hHS : ASet.HS p := ASet.HS_iff.mpr ⟨hsym, fun z hz => by
    rcases (hp z).mp hz with rfl | rfl
    · exact x.2
    · exact y.2⟩
  refine ⟨⟨p, hHS⟩, fun z => ?_⟩
  change ASet.mem z.1 p ↔ z = x ∨ z = y
  simp only [hp, Subtype.ext_iff]

lemma M.models_union : M ⊨ union := by
  simp only [Sentence.Realize, Formula.Realize, union, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_iff, BoundedFormula.realize_inf, M.mem_rel]
  intro x
  obtain ⟨u, hu⟩ := ASet.exists_sUnion x.1
  obtain ⟨Ex, hEx⟩ := (ASet.HS_iff.mp x.2).1
  have hsym : Symmetric u := by
    refine ⟨Ex, fun π hπ => ASet.ext fun z => ?_⟩
    have hx : ASet.act π x.1 = x.1 := hEx π hπ
    rw [ASet.mem_act_right, hu, hu]
    constructor
    · rintro ⟨y, hyx, hzy⟩
      refine ⟨ASet.act π y, ?_, ?_⟩
      · rw [← hx, ASet.mem_act_iff]; exact hyx
      · rwa [ASet.mem_act_right]
    · rintro ⟨y, hyx, hzy⟩
      refine ⟨ASet.act π⁻¹ y, ?_, ?_⟩
      · rw [← ASet.mem_act_iff π, ← ASet.act_mul, mul_inv_cancel, ASet.act_one, hx]; exact hyx
      · rwa [ASet.mem_act_iff]
  have hHS : ASet.HS u := ASet.HS_iff.mpr ⟨hsym, fun z hz => by
    obtain ⟨y, hyx, hzy⟩ := (hu z).mp hz
    exact (ASet.HS_iff.mp ((ASet.HS_iff.mp x.2).2 y hyx)).2 z hzy⟩
  refine ⟨⟨u, hHS⟩, fun z => ?_⟩
  change ASet.mem z.1 u ↔ ∃ y : M, ASet.mem y.1 x.1 ∧ ASet.mem z.1 y.1
  rw [hu]
  constructor
  · rintro ⟨y, hyx, hzy⟩
    exact ⟨⟨y, (ASet.HS_iff.mp x.2).2 y hyx⟩, hyx, hzy⟩
  · rintro ⟨y, hyx, hzy⟩
    exact ⟨y.1, hyx, hzy⟩

lemma M.models_powerSet : M ⊨ powerSet := by
  simp only [Sentence.Realize, Formula.Realize, powerSet, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_iff, M.mem_rel, M.subset_rel]
  intro x
  obtain ⟨p, hp⟩ := ASet.exists_powersetM x.1
  obtain ⟨Ex, hEx⟩ := (ASet.HS_iff.mp x.2).1
  have hsym : Symmetric p := by
    refine ⟨Ex, fun π hπ => ASet.ext fun y => ?_⟩
    have hx : ASet.act π x.1 = x.1 := hEx π hπ
    rw [ASet.mem_act_right, hp, hp]
    constructor
    · rintro ⟨hHSy, hsub⟩
      refine ⟨by simpa [← ASet.act_mul] using ASet.HS_act (π := π) hHSy, fun z hzy => ?_⟩
      have h1 : ASet.mem (ASet.act π⁻¹ z) (ASet.act π⁻¹ y) := (ASet.mem_act_iff π⁻¹ z y).mpr hzy
      have h2 := hsub (ASet.act π⁻¹ z) h1
      rw [← hx, ASet.mem_act_right]; exact h2
    · rintro ⟨hHSy, hsub⟩
      refine ⟨ASet.HS_act hHSy, fun z hzy => ?_⟩
      have h1 : ASet.mem (ASet.act π z) y := by
        rw [← ASet.mem_act_iff π⁻¹ (ASet.act π z) y, ← ASet.act_mul, inv_mul_cancel, ASet.act_one]
        exact hzy
      have h2 := hsub (ASet.act π z) h1
      rw [← ASet.mem_act_iff π z x.1, hx]; exact h2
  have hHS : ASet.HS p := ASet.HS_iff.mpr ⟨hsym, fun y hy => ((hp y).mp hy).1⟩
  refine ⟨⟨p, hHS⟩, fun y => ?_⟩
  change ASet.mem y.1 p ↔ ∀ z : M, ASet.mem z.1 y.1 → ASet.mem z.1 x.1
  rw [hp]
  constructor
  · rintro ⟨_, hsub⟩ z hzy
    exact hsub z.1 hzy
  · intro hsub
    refine ⟨y.2, fun z hzy => hsub ⟨z, (ASet.HS_iff.mp y.2).2 z hzy⟩ hzy⟩

lemma M.models_infinity : M ⊨ infinity := by
  simp only [Sentence.Realize, Formula.Realize, infinity, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    M.mem_rel, M.isEmpty_rel, M.successor_rel]
  refine ⟨⟨ASet.omega, ASet.HS_omega⟩, ?_, ?_⟩
  · refine ⟨⟨Quotient.mk APSet.setoid (APSet.vn 0), APSet.IsHS_vn 0⟩, ⟨0, APSet.Equiv.refl _⟩,
      fun z hz => ?_⟩
    cases z with
    | mk z hHSz =>
        change ASet.mem z (Quotient.mk APSet.setoid (APSet.vn 0)) at hz
        induction z using Quotient.ind with
        | _ z =>
            dsimp only [APSet.vn] at hz
            obtain ⟨a, _⟩ := hz
            exact PEmpty.elim a
  · intro a ha
    change ASet.mem a.1 ASet.omega at ha
    induction a with
    | mk a hHSa =>
        induction a using Quotient.ind with
        | _ a =>
            obtain ⟨n, hn⟩ := ha
            refine ⟨⟨Quotient.mk APSet.setoid (APSet.vn (n + 1)), APSet.IsHS_vn (n + 1)⟩,
              ⟨n + 1, APSet.Equiv.refl _⟩, fun z => ?_⟩
            induction z with
            | mk z hHSz =>
                induction z using Quotient.ind with
                | _ z =>
                    change APSet.Mem z (APSet.vn (n + 1)) ↔
                      APSet.Mem z a ∨ (⟨Quotient.mk APSet.setoid z, hHSz⟩ : M) =
                        ⟨Quotient.mk APSet.setoid a, hHSa⟩
                    rw [APSet.mem_vn_succ]
                    constructor
                    · rintro (h | h)
                      · exact Or.inl (h.congr_right hn.symm)
                      · exact Or.inr (Subtype.ext (Quotient.sound (h.trans hn.symm)))
                    · rintro (h | h)
                      · exact Or.inl (h.congr_right hn)
                      · exact Or.inr ((Quotient.exact (congrArg Subtype.val h)).trans hn)

lemma M.models_separation (n : ℕ) (φ : setLanguage.Formula (Fin (n + 1))) :
    M ⊨ separation n φ := by
  simp only [Sentence.Realize, separation, BoundedFormula.realize_alls,
    BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_iff,
    BoundedFormula.realize_inf, M.mem_rel]
  intro ps a
  let P : ASet → Prop := fun z =>
    ∃ hz : ASet.HS z, φ.Realize (Fin.snoc ps ⟨z, hz⟩)
  obtain ⟨b, hb⟩ := ASet.exists_sep a.1 P
  obtain ⟨Ea, hEa⟩ := (ASet.HS_iff.mp a.2).1
  have hEps : ∀ i : Fin n, ∃ E : Finset ℕ, HasSupport E (ps i).1 :=
    fun i => (ASet.HS_iff.mp (ps i).2).1
  choose Efun hEfun using hEps
  let E : Finset ℕ := Ea ∪ Finset.univ.biUnion Efun
  have hsym : Symmetric b := by
    refine ⟨E, fun π hπ => ASet.ext fun z => ?_⟩
    have ha : ASet.act π a.1 = a.1 := hEa π fun k hk => hπ k (Finset.mem_union_left _ hk)
    have hps : ∀ i : Fin n, M.act π (ps i) = ps i := fun i =>
      Subtype.ext (hEfun i π fun k hk =>
        hπ k (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hk⟩)))
    have hps_inv : ∀ i : Fin n, M.act π⁻¹ (ps i) = ps i := fun i =>
      (M.act_inv_eq_iff π (ps i) (ps i)).mpr (hps i).symm
    rw [ASet.mem_act_right, hb, hb]
    constructor
    · rintro ⟨hza, ⟨hz', hφ⟩⟩
      have hza' : ASet.mem z a.1 := by
        rw [← ha, ASet.mem_act_right]; exact hza
      have hz : ASet.HS z := (ASet.HS_iff.mp a.2).2 z hza'
      refine ⟨hza', hz, ?_⟩
      have hcomp : (M.actEquiv π) ∘ Fin.snoc ps ⟨ASet.act π⁻¹ z, hz'⟩ = Fin.snoc ps ⟨z, hz⟩ := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [Function.comp_apply, Fin.snoc_last, M.actEquiv_apply, M.act]
        · intro j
          simp [Function.comp_apply, Fin.snoc_castSucc, M.actEquiv_apply, hps j]
      have hreal := (StrongHomClass.realize_formula (M.actEquiv π) φ).mpr hφ
      rwa [hcomp] at hreal
    · rintro ⟨hza, ⟨hz, hφ⟩⟩
      have hza' : ASet.mem (ASet.act π⁻¹ z) a.1 := by
        rw [← ASet.mem_act_right, ha]; exact hza
      have hz' : ASet.HS (ASet.act π⁻¹ z) := ASet.HS_act hz
      refine ⟨hza', hz', ?_⟩
      have hcomp : (M.actEquiv π⁻¹) ∘ Fin.snoc ps ⟨z, hz⟩ = Fin.snoc ps ⟨ASet.act π⁻¹ z, hz'⟩ := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [Function.comp_apply, Fin.snoc_last, M.actEquiv_apply, M.act]
        · intro j
          simp [Function.comp_apply, Fin.snoc_castSucc, M.actEquiv_apply, hps_inv j]
      have hreal := (StrongHomClass.realize_formula (M.actEquiv π⁻¹) φ).mpr hφ
      rwa [hcomp] at hreal
  have hHS : ASet.HS b := ASet.HS_iff.mpr ⟨hsym, fun z hz => ((hb z).mp hz).2.1⟩
  refine ⟨⟨b, hHS⟩, fun z => ?_⟩
  have htest :
      (BoundedFormula.relabel (k := 0)
        (Sum.inr ∘ Fin.snoc (fun i : Fin n => i.castAdd 3) (Fin.last (n + 2))) φ).Realize
        (default : Empty → M) (Fin.snoc (Fin.snoc (Fin.snoc ps a) ⟨b, hHS⟩) z) ↔
        φ.Realize (Fin.snoc ps z) := by
    rw [BoundedFormula.realize_relabel]
    have hzero : (Fin.snoc (Fin.snoc (Fin.snoc ps a) ⟨b, hHS⟩) z ∘ Fin.natAdd (n + 3)) =
        (default : Fin 0 → M) := funext fun i => Fin.elim0 i
    have hfun : (Sum.elim (default : Empty → M)
          (Fin.snoc (Fin.snoc (Fin.snoc ps a) ⟨b, hHS⟩) z ∘ Fin.castAdd 0) ∘
          Sum.inr ∘ Fin.snoc (fun i : Fin n => i.castAdd 3) (Fin.last (n + 2))) =
        Fin.snoc ps z := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp [Function.comp_apply, Fin.snoc_last]
      · intro j
        simp only [Function.comp_apply, Sum.elim_inr, Fin.snoc_castSucc, Fin.castAdd_zero,
          Fin.cast_refl, id_eq]
        have h1 : j.castAdd 3 = j.castSucc.castSucc.castSucc := rfl
        rw [h1, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
    rw [hzero, hfun]
    rfl
  have hcast : (Fin.last n).castAdd 2 = (Fin.last n).castSucc.castSucc := rfl
  rw [htest, hcast]
  simp only [Fin.snoc_last, Fin.snoc_castSucc]
  have h1 : ASet.mem z.1 b ↔ ASet.mem z.1 a.1 ∧ P z.1 := hb z.1
  rw [h1]
  exact ⟨fun ⟨hza, _, hφ⟩ => ⟨hza, hφ⟩, fun ⟨hza, hφ⟩ => ⟨hza, z.2, hφ⟩⟩

instance : M ⊨ zermeloWithoutFoundation := by
  rw [Theory.model_iff]
  rintro σ (rfl | rfl | rfl | rfl | rfl | rfl | ⟨n, φ, rfl⟩)
  · exact M.models_extensionality
  · exact M.models_emptySet
  · exact M.models_pairing
  · exact M.models_union
  · exact M.models_powerSet
  · exact M.models_infinity
  · exact M.models_separation n φ

lemma wellFounded_fixed {b : M}
    (hb : (wellFoundedSet (0 : Fin 1)).Realize default ![b]) :
    ∀ y : M, ASet.mem y.1 b.1 → ∀ π : Equiv.Perm ℕ, ASet.act π y.1 = y.1 := by
  rw [M.wellFoundedSet_rel] at hb
  obtain ⟨t, hbt, htrans, hmin⟩ := hb
  simp only [Matrix.cons_val_zero] at hbt
  let P : ASet → Prop := fun x => ∃ π : Equiv.Perm ℕ, ASet.act π x ≠ x
  obtain ⟨s, hs⟩ := ASet.exists_sep t.1 P
  obtain ⟨Et, hEt⟩ := (ASet.HS_iff.mp t.2).1
  have hsym_s : Symmetric s := by
    refine ⟨Et, fun σ hσ => ASet.ext fun x => ?_⟩
    have ht : ASet.act σ t.1 = t.1 := hEt σ hσ
    rw [ASet.mem_act_right, hs, hs]
    constructor
    · rintro ⟨hxt, π, hπ⟩
      refine ⟨by rw [← ht, ASet.mem_act_right]; exact hxt, σ * π * σ⁻¹, fun heq => hπ ?_⟩
      have h1 := congrArg (ASet.act σ⁻¹) heq
      have hgrp : σ⁻¹ * (σ * π * σ⁻¹) = π * σ⁻¹ := by group
      rw [← ASet.act_mul, hgrp, ASet.act_mul] at h1
      exact h1
    · rintro ⟨hxt, π, hπ⟩
      refine ⟨by rw [← ASet.mem_act_right, ht]; exact hxt, σ⁻¹ * π * σ, fun heq => hπ ?_⟩
      have h1 := congrArg (ASet.act σ) heq
      have hgrp : σ * (σ⁻¹ * π * σ) = π * σ := by group
      rw [← ASet.act_mul, hgrp, ASet.act_mul] at h1
      simpa using h1
  have hHS_s : ASet.HS s := ASet.HS_iff.mpr ⟨hsym_s, fun x hx =>
    (ASet.HS_iff.mp t.2).2 x ((hs x).mp hx).1⟩
  have hs_empty : ∀ x : M, ¬ ASet.mem x.1 s := by
    intro x hxs
    have hsub : ∀ z : M, ASet.mem z.1 s → ASet.mem z.1 t.1 := fun z hz => ((hs z.1).mp hz).1
    have hne : ¬ ∀ z : M, ¬ ASet.mem z.1 s := fun hall => hall x hxs
    obtain ⟨m, hms, hm_min⟩ := hmin ⟨s, hHS_s⟩ hsub hne
    obtain ⟨hmt, π, hπ⟩ := (hs m.1).mp hms
    apply hπ
    apply ASet.ext
    intro z
    have hfix : ∀ w : ASet, ASet.mem w m.1 → ∀ σ : Equiv.Perm ℕ, ASet.act σ w = w := by
      intro w hwm σ
      have hwt : ASet.mem w t.1 :=
        htrans m hmt ⟨w, (ASet.HS_iff.mp m.2).2 w hwm⟩ hwm
      have hwHS : ASet.HS w := (ASet.HS_iff.mp m.2).2 w hwm
      by_contra hne_w
      have hws : ASet.mem w s := (hs w).mpr ⟨hwt, σ, hne_w⟩
      exact hm_min ⟨w, hwHS⟩ hws hwm
    constructor
    · intro hz
      rw [ASet.mem_act_right] at hz
      have h1 := hfix (ASet.act π⁻¹ z) hz π
      rw [← ASet.act_mul, mul_inv_cancel, ASet.act_one] at h1
      rwa [h1]
    · intro hz
      rw [ASet.mem_act_right]
      have h1 := hfix z hz π⁻¹
      rwa [h1]
  intro y hyb π
  have hyt : ASet.mem y.1 t.1 := htrans b hbt y hyb
  by_contra hne
  exact hs_empty y ((hs y.1).mpr ⟨hyt, π, hne⟩)

lemma atoms_not_wellFounded :
    ¬ (wellFoundedSet (0 : Fin 1)).Realize default (![⟨ASet.atoms, ASet.HS_atoms⟩] : Fin 1 → M) := by
  rw [M.wellFoundedSet_rel]
  rintro ⟨t, hAt, htrans, hmin⟩
  simp only [Matrix.cons_val_zero] at hAt
  let a0 : M := ⟨ASet.atom 0, ASet.HS_atom 0⟩
  have ha0_A : ASet.mem a0.1 ASet.atoms := (ASet.mem_atoms _).mpr ⟨0, rfl⟩
  have ha0_t : ASet.mem a0.1 t.1 := htrans ⟨ASet.atoms, ASet.HS_atoms⟩ hAt a0 ha0_A
  have hsub : ∀ z : M, ASet.mem z.1 a0.1 → ASet.mem z.1 t.1 := by
    intro z hz
    have hzeq : z.1 = ASet.atom 0 := ASet.mem_atom.mp hz
    rwa [hzeq]
  have hne : ¬ ∀ z : M, ¬ ASet.mem z.1 a0.1 := fun hall =>
    hall a0 (ASet.mem_atom.mpr rfl)
  obtain ⟨m, hma0, hm_min⟩ := hmin a0 hsub hne
  have hmeq : m = a0 := Subtype.ext (ASet.mem_atom.mp hma0)
  subst hmeq
  exact hm_min a0 (ASet.mem_atom.mpr rfl) (ASet.mem_atom.mpr rfl)

lemma not_models_main : ¬ (M ⊨ everyIllFoundedSetHasWellFoundedCopy) := by
  intro h
  simp only [Sentence.Realize, Formula.Realize, everyIllFoundedSetHasWellFoundedCopy,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_not,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf] at h
  let A : M := ⟨ASet.atoms, ASet.HS_atoms⟩
  have hnotwf : ¬ (wellFoundedSet (0 : Fin 1)).Realize default (Fin.snoc default A) := by
    have hfun : Fin.snoc (default : Fin 0 → M) A = ![A] := by
      funext i; fin_cases i; rfl
    rw [hfun]
    exact atoms_not_wellFounded
  obtain ⟨b, hwf_b, f, hbij⟩ := h A hnotwf
  have hwf_b' : (wellFoundedSet (0 : Fin 1)).Realize default ![b] := by
    rw [M.wellFoundedSet_rel] at hwf_b ⊢
    simpa [Fin.snoc] using hwf_b
  have hfix_b := wellFounded_fixed hwf_b'
  obtain ⟨Ef, hEf⟩ := (ASet.HS_iff.mp f.2).1
  let n₁ : ℕ := Ef.sup id + 1
  let n₂ : ℕ := Ef.sup id + 2
  have hn₁ : n₁ ∉ Ef := fun hmem => by
    have hle : id n₁ ≤ Ef.sup id := Finset.le_sup (f := id) hmem
    simp only [id_eq] at hle
    omega
  have hn₂ : n₂ ∉ Ef := fun hmem => by
    have hle : id n₂ ≤ Ef.sup id := Finset.le_sup (f := id) hmem
    simp only [id_eq] at hle
    omega
  have hne12 : n₁ ≠ n₂ := by omega
  let π : Equiv.Perm ℕ := Equiv.swap n₁ n₂
  have hf_fix : M.act π f = f := by
    apply Subtype.ext
    apply hEf π
    intro k hk
    have hk1 : k ≠ n₁ := fun heq => hn₁ (heq ▸ hk)
    have hk2 : k ≠ n₂ := fun heq => hn₂ (heq ▸ hk)
    exact Equiv.swap_apply_of_ne_of_ne hk1 hk2
  have hbij_parts := hbij
  simp only [bijection, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, M.mem_rel, M.equal_rel,
    M.graphValue_rel] at hbij_parts
  obtain ⟨⟨_, htotal⟩, hsurj_inj⟩ := hbij_parts
  let a₁ : M := ⟨ASet.atom n₁, ASet.HS_atom n₁⟩
  let a₂ : M := ⟨ASet.atom n₂, ASet.HS_atom n₂⟩
  have ha₁_A : ASet.mem a₁.1 A.1 := (ASet.mem_atoms _).mpr ⟨n₁, rfl⟩
  have htot1 := htotal a₁ (by simpa [Fin.snoc] using ha₁_A)
  obtain ⟨y, ⟨hyb, hgv1⟩, _⟩ := htot1
  have hyb' : ASet.mem y.1 b.1 := by simpa [Fin.snoc] using hyb
  have hgv1' : M.IsGraphValue f a₁ y := by simpa [Fin.snoc] using hgv1
  have hy_fix : M.act π y = y := Subtype.ext (hfix_b y hyb' π)
  have ha₁_act : M.act π a₁ = a₂ := by
    apply Subtype.ext
    simp [M.act, a₁, a₂, ASet.act_atom, π]
  have hgv2' : M.IsGraphValue f a₂ y := by
    have hact := hgv1'.act π
    rwa [hf_fix, ha₁_act, hy_fix] at hact
  obtain ⟨x, ⟨_, _⟩, huniq⟩ := hsurj_inj y (by simpa [Fin.snoc] using hyb')
  have hx1 : a₁ = x := by
    have h1 := huniq a₁ (by simpa [Fin.snoc] using hgv1')
    simpa [Fin.snoc] using h1
  have hx2 : a₂ = x := by
    have h2 := huniq a₂ (by simpa [Fin.snoc] using hgv2')
    simpa [Fin.snoc] using h2
  have ha12 : a₁ = a₂ := hx1.trans hx2.symm
  exact hne12 (ASet.atom_inj (congrArg Subtype.val ha12))

end OMA.P_mo_288011

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_288011.main) := by
  intro h
  exact OMA.P_mo_288011.not_models_main (h.realize_sentence OMA.P_mo_288011.M)
