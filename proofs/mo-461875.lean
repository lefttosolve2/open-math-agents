import OMAStatements.S_mo_461875
namespace OMA.S_mo_461875.Aux
open OMA.S_mo_461875
theorem comp_of_sup {X : Type} (r s : Setoid X) (h : Commutes s r) {x y : X}
    (hxy : (r ⊔ s).r x y) : ∃ z, r.r x z ∧ s.r z y := by
  let C : Setoid X :=
    { r := fun x y => ∃ z, r.r x z ∧ s.r z y
      iseqv := ⟨fun x => ⟨x, r.refl' x, s.refl' x⟩,
        fun {x y} ⟨z, h1, h2⟩ => by
          obtain ⟨w, hw1, hw2⟩ := h y z x (s.symm' h2) (r.symm' h1)
          exact ⟨w, hw1, hw2⟩,
        fun {x y w} ⟨z1, h1, h2⟩ ⟨z2, h3, h4⟩ => by
          obtain ⟨y', hy1, hy2⟩ := h z1 y z2 h2 h3
          exact ⟨y', r.trans' h1 hy1, s.trans' hy2 h4⟩⟩ }
  have hle : r ⊔ s ≤ C := sup_le
    (fun {a b} hab => ⟨b, hab, s.refl' b⟩) (fun {a b} hab => ⟨a, r.refl' a, hab⟩)
  exact hle hxy
abbrev V2 := Fin 3 → ZMod 2
abbrev V3 := Fin 3 → ZMod 3
abbrev XX := (ℕ → V2) × (ℕ → V3)

theorem card_eq : Cardinal.mk (ℕ → ZMod 2) = Cardinal.mk (ℕ → ZMod 3) := by
  simp only [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.mk_nat, Cardinal.mk_fintype, ZMod.card]
  rw [Cardinal.nat_power_aleph0 (by norm_num), Cardinal.nat_power_aleph0 (by norm_num)]

noncomputable def ff : (ℕ → ZMod 2) ≃ (ℕ → ZMod 3) := Classical.choice (Cardinal.eq.1 card_eq)

def E0 : Submodule (ZMod 3) V3 := Submodule.span (ZMod 3) {![1, 0, 0]}

theorem mem_E0 (w : V3) : w ∈ E0 ↔ w 1 = 0 ∧ w 2 = 0 := by
  unfold E0
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; simp
  · rintro ⟨h1, h2⟩
    refine ⟨w 0, ?_⟩
    funext i; fin_cases i <;> simp [h1, h2]

def u0 : Submodule (ZMod 2) V2 := LinearMap.ker (LinearMap.proj 2)

theorem mem_u0 (w : V2) : w ∈ u0 ↔ w 2 = 0 := by
  unfold u0; simp

noncomputable def β (x : XX) : ℕ → V3 := fun n => ![ff (fun m => x.1 m 2) n, x.2 n 1, x.2 n 2]

theorem β_surj : Function.Surjective β := by
  intro w
  refine ⟨(fun m => ![0, 0, ff.symm (fun k => w k 0) m], w), ?_⟩
  funext n i
  fin_cases i <;> simp [β]

/-- pointwise coset setoid -/
def PW {R M : Type} [Ring R] [AddCommGroup M] [Module R M] (W : Submodule R M) :
    Setoid (ℕ → M) where
  r x y := ∀ n, x n - y n ∈ W
  iseqv := ⟨fun x n => by simp, fun {x y} h n => by
      have := W.neg_mem (h n); rwa [neg_sub] at this,
    fun {x y z} h1 h2 n => by
      have := W.add_mem (h1 n) (h2 n); rwa [sub_add_sub_cancel] at this⟩

def AA (W : Submodule (ZMod 2) V2) : Setoid XX where
  r x y := (∀ n, x.1 n - y.1 n ∈ W) ∧ ∀ n, x.2 n - y.2 n ∈ E0
  iseqv := ⟨fun x => ⟨fun n => by simp, fun n => by simp⟩,
    fun {x y} h => ⟨fun n => by
      have := W.neg_mem (h.1 n); rwa [neg_sub] at this, fun n => by
      have := E0.neg_mem (h.2 n); rwa [neg_sub] at this⟩,
    fun {x y z} h1 h2 => ⟨fun n => by
      have := W.add_mem (h1.1 n) (h2.1 n); rwa [sub_add_sub_cancel] at this, fun n => by
      have := E0.add_mem (h1.2 n) (h2.2 n); rwa [sub_add_sub_cancel] at this⟩⟩

noncomputable def CC (W : Submodule (ZMod 3) V3) : Setoid XX := Setoid.comap β (PW W)

theorem PW_inf {R M : Type} [Ring R] [AddCommGroup M] [Module R M] (W1 W2 : Submodule R M) :
    PW (W1 ⊓ W2) = PW W1 ⊓ PW W2 := by
  ext x y
  show (∀ n, _ ∈ W1 ⊓ W2) ↔ (∀ n, _ ∈ W1) ∧ (∀ n, _ ∈ W2)
  simp only [Submodule.mem_inf, forall_and]

theorem PW_sup {R M : Type} [Ring R] [AddCommGroup M] [Module R M] (W1 W2 : Submodule R M) :
    PW (W1 ⊔ W2) = PW W1 ⊔ PW W2 := by
  apply le_antisymm
  · intro x y h
    have h' : ∀ n, ∃ a ∈ W1, ∃ b ∈ W2, a + b = x n - y n := fun n => Submodule.mem_sup.1 (h n)
    choose a ha b hb hab using h'
    have h1 : (PW W1).r x (fun n => x n - a n) := fun n => by simpa using ha n
    have h2 : (PW W2).r (fun n => x n - a n) y := fun n => by
      have := hab n
      have e : x n - a n - y n = b n := by rw [sub_right_comm, ← this]; abel
      simpa [e] using hb n
    exact (PW W1 ⊔ PW W2).trans' ((le_sup_left : PW W1 ≤ _) h1) ((le_sup_right : PW W2 ≤ _) h2)
  · apply sup_le
    · intro x y h n; exact Submodule.mem_sup_left (h n)
    · intro x y h n; exact Submodule.mem_sup_right (h n)

theorem PW_comm {R M : Type} [Ring R] [AddCommGroup M] [Module R M] (W1 W2 : Submodule R M) :
    Commutes (PW W1) (PW W2) := by
  intro x y z h1 h2
  refine ⟨fun n => x n - y n + z n, fun n => ?_, fun n => ?_⟩
  · have := h2 n; rwa [show x n - (x n - y n + z n) = y n - z n by abel]
  · have := h1 n; rwa [show x n - y n + z n - z n = x n - y n by abel]

theorem PW_mono {R M : Type} [Ring R] [AddCommGroup M] [Module R M] {W1 W2 : Submodule R M}
    (h : W1 ≤ W2) : PW W1 ≤ PW W2 := fun {x y} hx n => h (hx n)

theorem AA_inf (W1 W2 : Submodule (ZMod 2) V2) : AA (W1 ⊓ W2) = AA W1 ⊓ AA W2 := by
  ext x y
  show ((∀ n, _ ∈ W1 ⊓ W2) ∧ _) ↔ ((∀ n, _ ∈ W1) ∧ _) ∧ ((∀ n, _ ∈ W2) ∧ _)
  simp only [Submodule.mem_inf, forall_and]
  tauto

theorem AA_sup (W1 W2 : Submodule (ZMod 2) V2) : AA (W1 ⊔ W2) = AA W1 ⊔ AA W2 := by
  apply le_antisymm
  · intro x y h
    have h' : ∀ n, ∃ a ∈ W1, ∃ b ∈ W2, a + b = x.1 n - y.1 n := fun n => Submodule.mem_sup.1 (h.1 n)
    choose a ha b hb hab using h'
    have h1 : (AA W1).r x ((fun n => x.1 n - a n), x.2) :=
      ⟨fun n => by simpa using ha n, fun n => by simp⟩
    have h2 : (AA W2).r ((fun n => x.1 n - a n), x.2) y := ⟨fun n => by
      have := hab n
      have e : x.1 n - a n - y.1 n = b n := by rw [sub_right_comm, ← this]; abel
      simpa [e] using hb n, h.2⟩
    exact (AA W1 ⊔ AA W2).trans' ((le_sup_left : AA W1 ≤ _) h1) ((le_sup_right : AA W2 ≤ _) h2)
  · apply sup_le
    · intro x y h; exact ⟨fun n => Submodule.mem_sup_left (h.1 n), h.2⟩
    · intro x y h; exact ⟨fun n => Submodule.mem_sup_right (h.1 n), h.2⟩

theorem AA_comm (W1 W2 : Submodule (ZMod 2) V2) : Commutes (AA W1) (AA W2) := by
  intro x y z h1 h2
  refine ⟨x - y + z, ⟨fun n => ?_, fun n => ?_⟩, ⟨fun n => ?_, fun n => ?_⟩⟩
  · have := h2.1 n; simp only [Prod.fst_add, Prod.fst_sub, Pi.add_apply, Pi.sub_apply]
    rwa [show x.1 n - (x.1 n - y.1 n + z.1 n) = y.1 n - z.1 n by abel]
  · have := h2.2 n; simp only [Prod.snd_add, Prod.snd_sub, Pi.add_apply, Pi.sub_apply]
    rwa [show x.2 n - (x.2 n - y.2 n + z.2 n) = y.2 n - z.2 n by abel]
  · have := h1.1 n; simp only [Prod.fst_add, Prod.fst_sub, Pi.add_apply, Pi.sub_apply]
    rwa [show x.1 n - y.1 n + z.1 n - z.1 n = x.1 n - y.1 n by abel]
  · have := h1.2 n; simp only [Prod.snd_add, Prod.snd_sub, Pi.add_apply, Pi.sub_apply]
    rwa [show x.2 n - y.2 n + z.2 n - z.2 n = x.2 n - y.2 n by abel]

theorem AA_mono {W1 W2 : Submodule (ZMod 2) V2} (h : W1 ≤ W2) : AA W1 ≤ AA W2 :=
  fun {x y} hx => ⟨fun n => h (hx.1 n), hx.2⟩

theorem comap_sup_surj {α γ : Type} (f : α → γ) (hf : Function.Surjective f) (r s : Setoid γ) :
    Setoid.comap f (r ⊔ s) = Setoid.comap f r ⊔ Setoid.comap f s := by
  apply le_antisymm
  · intro x y h
    have key : ∀ a b, Relation.EqvGen (fun a b => r a b ∨ s a b) a b → ∀ x y, f x = a → f y = b →
        (Setoid.comap f r ⊔ Setoid.comap f s).r x y := by
      intro a b hab
      induction hab with
      | rel a b hr =>
        intro x y hx hy
        rcases hr with hr | hr
        · exact (le_sup_left : Setoid.comap f r ≤ _) (show r (f x) (f y) by rw [hx, hy]; exact hr)
        · exact (le_sup_right : Setoid.comap f s ≤ _) (show s (f x) (f y) by rw [hx, hy]; exact hr)
      | refl a =>
        intro x y hx hy
        exact (le_sup_left : Setoid.comap f r ≤ _) (show r (f x) (f y) by rw [hx, hy])
      | symm a b _ ih =>
        intro x y hx hy
        exact (Setoid.symm' _ (ih y x hy hx))
      | trans a b c _ _ ih1 ih2 =>
        intro x y hx hy
        obtain ⟨m, hm⟩ := hf b
        exact Setoid.trans' _ (ih1 x m hx hm) (ih2 m y hm hy)
    have h' : (r ⊔ s) (f x) (f y) := h
    rw [Setoid.sup_eq_eqvGen] at h'
    exact key _ _ h' x y rfl rfl
  · apply sup_le
    · intro x y h; exact (le_sup_left : r ≤ r ⊔ s) h
    · intro x y h; exact (le_sup_right : s ≤ r ⊔ s) h

theorem comap_comm_surj {α γ : Type} (f : α → γ) (hf : Function.Surjective f) (r s : Setoid γ)
    (h : Commutes r s) : Commutes (Setoid.comap f r) (Setoid.comap f s) := by
  intro x y z h1 h2
  obtain ⟨w, hw1, hw2⟩ := h (f x) (f y) (f z) h1 h2
  obtain ⟨y', rfl⟩ := hf w
  exact ⟨y', hw1, hw2⟩

theorem CC_sup (W1 W2 : Submodule (ZMod 3) V3) : CC (W1 ⊔ W2) = CC W1 ⊔ CC W2 := by
  unfold CC; rw [PW_sup, comap_sup_surj β β_surj]

theorem CC_inf (W1 W2 : Submodule (ZMod 3) V3) : CC (W1 ⊓ W2) = CC W1 ⊓ CC W2 := by
  unfold CC; rw [PW_inf]; rfl

theorem CC_comm (W1 W2 : Submodule (ZMod 3) V3) : Commutes (CC W1) (CC W2) :=
  comap_comm_surj β β_surj _ _ (PW_comm W1 W2)

theorem CC_mono {W1 W2 : Submodule (ZMod 3) V3} (h : W1 ≤ W2) : CC W1 ≤ CC W2 :=
  fun {x y} hx => PW_mono h hx
end OMA.S_mo_461875.Aux
namespace OMA.S_mo_461875.Abs

structure Good {L : Type} [Lattice L] {Q : Type} (R : L → Q → Q → Prop) (z0 : L) : Prop where
  refl : ∀ a x, R a x x
  symm : ∀ a x y, R a x y → R a y x
  trans : ∀ a x y z, R a x y → R a y z → R a x z
  sup : ∀ a b x z, R (a ⊔ b) x z → ∃ y, R a x y ∧ R b y z
  sup' : ∀ a b x y z, R a x y → R b y z → R (a ⊔ b) x z
  inf : ∀ a b x y, R a x y → R b x y → R (a ⊓ b) x y
  mono : ∀ a b, a ≤ b → ∀ x y, R a x y → R b x y
  bot : ∀ x y, R z0 x y → x = y

section
variable {L : Type} [Lattice L] {Q : Type} {R : L → Q → Q → Prop} {z0 : L}

theorem Good.decomp (hR : Good R z0) {a b c : L} {x y : Q} (h : R a x y) (hle : a ≤ b ⊔ c) :
    ∃ z, R b x z ∧ R c z y := hR.sup b c x y (hR.mono _ _ hle x y h)

theorem Good.comp (hR : Good R z0) {a b c : L} {x y z : Q} (h1 : R a x y) (h2 : R b y z)
    (hle : a ⊔ b ≤ c) : R c x z := hR.mono _ _ hle x z (hR.sup' a b x y z h1 h2)

theorem Good.meet (hR : Good R z0) {a b c : L} {x y : Q} (h1 : R a x y) (h2 : R b x y)
    (hle : a ⊓ b ≤ c) : R c x y := hR.mono _ _ hle x y (hR.inf a b x y h1 h2)

theorem Good.eq (hR : Good R z0) {a b : L} {x y : Q} (h1 : R a x y) (h2 : R b x y)
    (hle : a ⊓ b ≤ z0) : x = y := hR.bot x y (hR.meet h1 h2 hle)
end

theorem card_mod2 {α : Type} [Fintype α] [DecidableEq α] (f : α → α) (hf : ∀ x, f (f x) = x) :
    Fintype.card α ≡ Fintype.card (Function.fixedPoints f) [MOD 2] := by
  have h := @Equiv.Perm.card_fixedPoints_modEq α _ _ (f : Function.End α) 2 1 ⟨Nat.prime_two⟩
    (by funext x; exact hf x)
  convert h

theorem parity_rel {α : Type} [Finite α] (S : α → α → Prop) (hex : ∀ x, ∃ y, S x y)
    (huniq : ∀ x y z, S x y → S x z → y = z) (hsymm : ∀ x y, S x y → S y x) :
    Nat.card α % 2 = Nat.card {x // S x x} % 2 := by
  classical
  have := Fintype.ofFinite α
  let f : α → α := fun x => Classical.choose (hex x)
  have hf : ∀ x, S x (f x) := fun x => Classical.choose_spec (hex x)
  have hinv : ∀ x, f (f x) = x := fun x => huniq _ _ _ (hf (f x)) (hsymm _ _ (hf x))
  have h := card_mod2 f hinv
  have e : Function.fixedPoints f = {x | S x x} := by
    ext x
    simp only [Function.mem_fixedPoints, Function.IsFixedPt, Set.mem_ofPred_eq]
    constructor
    · intro h; have := hf x; rwa [h] at this
    · intro h; exact huniq _ _ _ (hf x) h
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have h2 : Fintype.card (Function.fixedPoints f) = Fintype.card {x // S x x} := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact congrArg (fun s : Set α => Nat.card s) e
  rw [← h2]; exact h

end OMA.S_mo_461875.Abs
namespace OMA.S_mo_461875.Abs
section
variable {L : Type} [Lattice L] {Q : Type} {R : L → Q → Q → Prop} {z0 : L}

theorem char2 (hR : Good R z0) [Finite Q] (e1 e2 e3 e4 e5 e6 e7 : L)
    (h1 : e2 ≤ e6 ⊔ e4) (h2 : e6 ⊓ e4 ≤ z0) (h3 : e2 ⊓ e4 ≤ z0) (h4 : e2 ⊓ e6 ≤ z0)
    (h5 : e6 ≤ e2 ⊔ e4) (h6 : e4 ≤ e1 ⊔ e5) (h7 : (e1 ⊔ e6) ⊓ (e5 ⊔ e2) ≤ e7)
    (h8 : (e7 ⊔ e4) ⊓ (e1 ⊔ e2) ≤ e3) (h9 : (e3 ⊔ e5) ⊓ (e2 ⊔ e4) ≤ e6) (h10 : e4 ≤ e2 ⊔ e6)
    (o t0 : Q) (ho : R e4 t0 o) (hne : t0 ≠ o) : Nat.card {t // R e4 t o} % 2 = 0 := by
  obtain ⟨q, hq1, hq2⟩ := hR.decomp (hR.symm _ _ _ ho) h10
  have hqo : q ≠ o := by
    rintro rfl
    exact hne (hR.eq (hR.symm _ _ _ hq2) ho h2)
  let S : {t // R e4 t o} → {t // R e4 t o} → Prop := fun t y =>
    ∃ t', R e6 t.1 t' ∧ R e4 t' q ∧ R e2 t' y.1
  have key := parity_rel S ?_ ?_ ?_
  · rw [key]
    have : IsEmpty {x // S x x} := by
      constructor
      rintro ⟨t, t', ht1, ht2, ht3⟩
      have : t.1 = t' := hR.eq ht1 (hR.symm _ _ _ ht3) (by rw [inf_comm]; exact h4)
      subst this
      exact hqo (hR.eq (hR.trans _ _ _ _ (hR.symm _ _ _ ht2) t.2) (hR.symm _ _ _ hq1)
        (by rw [inf_comm]; exact h3))
    simp
  · rintro ⟨t, ht⟩
    have a1 : R (e4 ⊔ e2) t q := hR.sup' _ _ _ _ _ ht hq1
    obtain ⟨t', ht1, ht2⟩ := hR.decomp a1 (sup_le le_sup_right h1)
    have a2 : R (e4 ⊔ e2) t' o := hR.sup' _ _ _ _ _ ht2 (hR.symm _ _ _ hq1)
    obtain ⟨y, hy1, hy2⟩ := hR.decomp a2 (sup_comm e4 e2).le
    exact ⟨⟨y, hy2⟩, t', ht1, ht2, hy1⟩
  · rintro ⟨t, ht⟩ ⟨y, hy⟩ ⟨z, hz⟩ ⟨t1, a1, a2, a3⟩ ⟨t2, b1, b2, b3⟩
    have e : t1 = t2 := hR.eq (hR.trans _ _ _ _ (hR.symm _ _ _ a1) b1)
      (hR.trans _ _ _ _ a2 (hR.symm _ _ _ b2)) h2
    subst e
    exact Subtype.ext (hR.eq (hR.trans _ _ _ _ (hR.symm _ _ _ a3) b3)
      (hR.trans _ _ _ _ hy (hR.symm _ _ _ hz)) h3)
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ ⟨x', a1, a2, a3⟩
    have hxy : R e4 x y := hR.trans _ _ _ _ hx (hR.symm _ _ _ hy)
    obtain ⟨x'', b1, b2⟩ := hR.decomp a1 h5
    obtain ⟨u, c1, c2⟩ := hR.decomp hxy h6
    have d1 : R e7 u x' := hR.meet (hR.sup' _ _ _ _ _ (hR.symm _ _ _ c1) a1)
      (hR.sup' _ _ _ _ _ c2 (hR.symm _ _ _ a3)) h7
    have d2 : R e3 u x'' := hR.meet (hR.sup' _ _ _ _ _ d1 (hR.symm _ _ _ b2))
      (hR.sup' _ _ _ _ _ (hR.symm _ _ _ c1) b1) h8
    have d3 : R e6 x'' y := hR.meet (hR.sup' _ _ _ _ _ (hR.symm _ _ _ d2) c2)
      (hR.sup' _ _ _ _ _ (hR.symm _ _ _ b1) hxy) h9
    exact ⟨x'', hR.symm _ _ _ d3, hR.trans _ _ _ _ b2 a2, hR.symm _ _ _ b1⟩

end
end OMA.S_mo_461875.Abs
namespace OMA.S_mo_461875.Abs
section
variable {L : Type} [Lattice L] {Q : Type} {R : L → Q → Q → Prop} {z0 : L}

theorem char3 (hR : Good R z0) [Finite Q] (A B C D E F G H Lp b2 p4 : L)
    (c1 : A ≤ B ⊔ C) (c2 : B ⊓ C ≤ b2) (c3 : C ≤ D ⊔ A) (c4 : A ≤ b2 ⊔ p4) (c5 : b2 ≤ D)
    (c6 : D ⊓ p4 ≤ z0) (c7 : A ≤ E ⊔ G) (c8 : (G ⊔ C) ⊓ (E ⊔ D) ≤ Lp)
    (c9 : (Lp ⊔ B) ⊓ (E ⊔ A) ≤ F) (c10 : (Lp ⊔ C) ⊓ (E ⊔ B) ≤ H) (c11 : (F ⊔ H) ⊓ (A ⊔ C) ≤ D)
    (c12 : B ⊓ D ≤ b2) (c13 : A ⊓ C ≤ b2) (c14 : b2 ⊓ p4 ≤ z0) (c15 : p4 ≤ A) (c16 : b2 ≤ C)
    (o : Q) : Nat.card {t // R p4 t o} % 2 = 1 := by
  let S : {t // R p4 t o} → {t // R p4 t o} → Prop := fun p p' =>
    ∃ m, R B p.1 m ∧ R C m o ∧ R D m p'.1
  have hA : ∀ {t}, R p4 t o → R A t o := fun h => hR.mono _ _ c15 _ _ h
  have key := parity_rel S ?_ ?_ ?_
  · rw [key]
    have : Nat.card {x // S x x} = 1 := by
      rw [Nat.card_eq_one_iff_unique]
      refine ⟨⟨fun ⟨⟨p, hp⟩, m, h1, h2, h3⟩ ⟨⟨p', hp'⟩, m', h1', h2', h3'⟩ => ?_⟩, ?_⟩
      · have e : ∀ p, R p4 p o → ∀ m, R B p m → R C m o → R D m p → p = o := by
          intro p hp m h1 h2 h3
          have k1 : R b2 p m := hR.meet h1 (hR.symm _ _ _ h3) c12
          have k2 : R C p o := hR.comp k1 h2 (sup_le c16 le_rfl)
          have k3 : R b2 p o := hR.meet (hA hp) k2 c13
          exact hR.eq k3 hp c14
        have := e p hp m h1 h2 h3
        have := e p' hp' m' h1' h2' h3'
        subst_vars; rfl
      · exact ⟨⟨⟨o, hR.refl _ _⟩, o, hR.refl _ _, hR.refl _ _, hR.refl _ _⟩⟩
    rw [this]
  · rintro ⟨p, hp⟩
    obtain ⟨m, h1, h2⟩ := hR.decomp (hA hp) c1
    obtain ⟨ps, h3, h4⟩ := hR.decomp h2 c3
    obtain ⟨v, h5, h6⟩ := hR.decomp h4 c4
    exact ⟨⟨v, h6⟩, m, h1, h2, hR.comp h3 h5 (sup_le le_rfl c5)⟩
  · rintro ⟨p, hp⟩ ⟨y, hy⟩ ⟨z, hz⟩ ⟨m, a1, a2, a3⟩ ⟨m', b1, b2', b3⟩
    have e1 : R b2 m m' := hR.meet (hR.trans _ _ _ _ (hR.symm _ _ _ a1) b1)
      (hR.trans _ _ _ _ a2 (hR.symm _ _ _ b2')) c2
    have e2 : R D y z := hR.trans _ _ _ _ (hR.comp (hR.symm _ _ _ a3) e1 (sup_le le_rfl c5)) b3
    exact Subtype.ext (hR.eq e2 (hR.trans _ _ _ _ hy (hR.symm _ _ _ hz)) c6)
  · rintro ⟨p, hp⟩ ⟨p', hp'⟩ ⟨m, a1, a2, a3⟩
    obtain ⟨n, n1, n2⟩ := hR.decomp (hA hp') c1
    obtain ⟨u, u1, u2⟩ := hR.decomp (hA hp') c7
    have hpp : R A p' p := hR.mono _ _ c15 _ _ (hR.trans _ _ _ _ hp' (hR.symm _ _ _ hp))
    have d1 : R Lp u m := hR.meet (hR.sup' _ _ _ _ _ u2 (hR.symm _ _ _ a2))
      (hR.sup' _ _ _ _ _ (hR.symm _ _ _ u1) (hR.symm _ _ _ a3)) c8
    have d2 : R F u p := hR.meet (hR.sup' _ _ _ _ _ d1 (hR.symm _ _ _ a1))
      (hR.sup' _ _ _ _ _ (hR.symm _ _ _ u1) hpp) c9
    have d3 : R H u n := hR.meet (hR.sup' _ _ _ _ _ d1 (hR.trans _ _ _ _ a2 (hR.symm _ _ _ n2)))
      (hR.sup' _ _ _ _ _ (hR.symm _ _ _ u1) n1) c10
    have d4 : R D p n := hR.meet (hR.sup' _ _ _ _ _ (hR.symm _ _ _ d2) d3)
      (hR.sup' _ _ _ _ _ (hA hp) (hR.symm _ _ _ n2)) c11
    exact ⟨n, n1, n2, hR.symm _ _ _ d4⟩

end
end OMA.S_mo_461875.Abs
namespace OMA.S_mo_461875.Sub
open Submodule

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M]

theorem mem_sup2 {a b w : M} : w ∈ span K {a} ⊔ span K {b} ↔ ∃ c d : K, c • a + d • b = w := by
  rw [Submodule.mem_sup]
  simp only [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨_, ⟨c, rfl⟩, _, ⟨d, rfl⟩, rfl⟩; exact ⟨c, d, rfl⟩
  · rintro ⟨c, d, rfl⟩; exact ⟨_, ⟨c, rfl⟩, _, ⟨d, rfl⟩, rfl⟩

theorem le_sup2 {a b v : M} (c d : K) (h : c • a + d • b = v) :
    span K {v} ≤ span K {a} ⊔ span K {b} := by
  rw [Submodule.span_le, Set.singleton_subset_iff]
  exact mem_sup2.2 ⟨c, d, h⟩

theorem inf_le2 {a b c d v : M}
    (h : ∀ c1 d1 c2 d2 : K, c1 • a + d1 • b = c2 • c + d2 • d → ∃ e : K, e • v = c1 • a + d1 • b) :
    (span K {a} ⊔ span K {b}) ⊓ (span K {c} ⊔ span K {d}) ≤ span K {v} := by
  rintro w ⟨h1, h2⟩
  obtain ⟨c1, d1, rfl⟩ := mem_sup2.1 h1
  obtain ⟨c2, d2, e2⟩ := mem_sup2.1 h2
  exact Submodule.mem_span_singleton.2 (h c1 d1 c2 d2 e2.symm)

theorem inf_bot {a b : M} (h : ∀ c d : K, c • a = d • b → c • a = 0) :
    span K {a} ⊓ span K {b} ≤ ⊥ := by
  rintro w ⟨h1, h2⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h1
  obtain ⟨d, e⟩ := Submodule.mem_span_singleton.1 h2
  exact (Submodule.mem_bot K).2 (h c d e.symm)

abbrev W2 := Fin 3 → ZMod 2
abbrev W3 := Fin 3 → ZMod 3

def f1 : W2 := ![1,0,0]
def f2 : W2 := ![0,1,0]
def f3 : W2 := ![1,1,0]
def f4 : W2 := ![0,0,1]
def f5 : W2 := ![1,0,1]
def f6 : W2 := ![0,1,1]
def f7 : W2 := ![1,1,1]

theorem t7 : (span (ZMod 2) {f1} ⊔ span (ZMod 2) {f6}) ⊓ (span (ZMod 2) {f5} ⊔ span (ZMod 2) {f2})
    ≤ span (ZMod 2) {f7} := inf_le2 (by unfold f1 f2 f5 f6 f7; decide)

def gA : W3 := ![1,0,0]
def gC : W3 := ![1,1,0]
def gG : W3 := ![1,0,2]
def gE : W3 := ![0,0,1]
def gD : W3 := ![1,2,0]
def gL : W3 := ![1,2,1]
theorem t8 : (span (ZMod 3) {gG} ⊔ span (ZMod 3) {gC}) ⊓ (span (ZMod 3) {gE} ⊔ span (ZMod 3) {gD})
    ≤ span (ZMod 3) {gL} := inf_le2 (by unfold gG gC gE gD gL; decide)

end OMA.S_mo_461875.Sub
namespace OMA.S_mo_461875.QuotP
open OMA.S_mo_461875 OMA.S_mo_461875.Abs

section
variable {L : Type} [Lattice L] {B : Type} (ψ : L → Setoid B) (z0 : L)

def QR (l : L) (a b : Quotient (ψ z0)) : Prop :=
  ∃ x y, Quotient.mk (ψ z0) x = a ∧ Quotient.mk (ψ z0) y = b ∧ ψ l x y

variable {ψ z0}

theorem psi_mono (h : IsLinearRep ψ) {a b : L} (hab : a ≤ b) {x y : B} (hxy : ψ a x y) :
    ψ b x y := by
  have : ψ a = ψ a ⊓ ψ b := by rw [← h.2.2.1, inf_eq_left.2 hab]
  rw [this] at hxy; exact (Setoid.inf_iff_and.1 hxy).2

theorem QR_mk (h : IsLinearRep ψ) (hz : ∀ l, z0 ≤ l) {l : L} {x y : B} :
    QR ψ z0 l (Quotient.mk _ x) (Quotient.mk _ y) ↔ ψ l x y := by
  constructor
  · rintro ⟨x', y', hx, hy, hl⟩
    have e1 : ψ z0 x' x := Quotient.exact hx
    have e2 : ψ z0 y' y := Quotient.exact hy
    exact (ψ l).trans' ((ψ l).symm' (psi_mono h (hz l) e1)) ((ψ l).trans' hl (psi_mono h (hz l) e2))
  · intro hl; exact ⟨x, y, rfl, rfl, hl⟩

theorem QR_good (h : IsLinearRep ψ) (hz : ∀ l, z0 ≤ l) : Good (QR ψ z0) z0 where
  refl a x := by
    induction x using Quotient.ind; exact (QR_mk h hz).2 ((ψ a).refl' _)
  symm a x y := by
    induction x using Quotient.ind; induction y using Quotient.ind
    rw [QR_mk h hz, QR_mk h hz]; exact (ψ a).symm'
  trans a x y z := by
    induction x using Quotient.ind; induction y using Quotient.ind; induction z using Quotient.ind
    rw [QR_mk h hz, QR_mk h hz, QR_mk h hz]; exact (ψ a).trans'
  sup a b x z := by
    induction x using Quotient.ind; induction z using Quotient.ind
    rw [QR_mk h hz, h.2.1]
    intro hab
    obtain ⟨y, h1, h2⟩ := Aux.comp_of_sup (ψ a) (ψ b) (h.2.2.2 b a) hab
    exact ⟨Quotient.mk _ y, (QR_mk h hz).2 h1, (QR_mk h hz).2 h2⟩
  sup' a b x y z := by
    induction x using Quotient.ind; induction y using Quotient.ind; induction z using Quotient.ind
    rw [QR_mk h hz, QR_mk h hz, QR_mk h hz, h.2.1]
    intro h1 h2
    exact (ψ a ⊔ ψ b).trans' ((le_sup_left : ψ a ≤ _) h1) ((le_sup_right : ψ b ≤ _) h2)
  inf a b x y := by
    induction x using Quotient.ind; induction y using Quotient.ind
    rw [QR_mk h hz, QR_mk h hz, QR_mk h hz, h.2.2.1]
    intro h1 h2; exact Setoid.inf_iff_and.2 ⟨h1, h2⟩
  mono a b hab x y := by
    induction x using Quotient.ind; induction y using Quotient.ind
    rw [QR_mk h hz, QR_mk h hz]; exact psi_mono h hab
  bot x y := by
    induction x using Quotient.ind; induction y using Quotient.ind
    rw [QR_mk h hz]; intro h1; exact Quotient.sound h1

end
end OMA.S_mo_461875.QuotP
namespace OMA.S_mo_461875.Aux
open OMA.S_mo_461875

theorem u0_coatom (W : Submodule (ZMod 2) V2) : W ⊔ u0 = u0 ∨ W ⊔ u0 = ⊤ := by
  by_cases h : W ≤ u0
  · left; exact sup_eq_right.2 h
  · right
    obtain ⟨w, hw, hw2⟩ := Set.not_subset.1 h
    rw [SetLike.mem_coe, mem_u0] at hw2
    have h1 : w 2 = 1 := by
      generalize w 2 = a at hw2; revert a; decide
    rw [eq_top_iff]
    intro v _
    rw [Submodule.mem_sup]
    refine ⟨(v 2) • w, W.smul_mem _ hw, v - (v 2) • w, ?_, by abel⟩
    rw [mem_u0]; simp [h1]

theorem E0_atom (W : Submodule (ZMod 3) V3) : E0 ⊓ W = ⊥ ∨ E0 ⊓ W = E0 := by
  by_cases h : (![1, 0, 0] : V3) ∈ W
  · right; apply inf_eq_left.2
    unfold E0; rw [Submodule.span_le, Set.singleton_subset_iff]; exact h
  · left
    rw [eq_bot_iff]
    rintro w ⟨h1, h2⟩
    unfold E0 at h1
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h1
    rw [Submodule.mem_bot]
    by_cases hc : c = 0
    · simp [hc]
    · exfalso; apply h
      have := W.smul_mem c⁻¹ h2
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

theorem AA_u0 : AA u0 = CC ⊥ := by
  ext x y
  show ((∀ n, x.1 n - y.1 n ∈ u0) ∧ ∀ n, x.2 n - y.2 n ∈ E0) ↔ ∀ n, β x n - β y n ∈ (⊥ : Submodule (ZMod 3) V3)
  simp only [mem_u0, mem_E0, Submodule.mem_bot, sub_eq_zero, Pi.sub_apply]
  constructor
  · rintro ⟨h1, h2⟩ n
    have e : (fun m => x.1 m 2) = (fun m => y.1 m 2) := funext h1
    funext i; fin_cases i <;> simp [β, e, (h2 n).1, (h2 n).2]
  · intro h
    have h' : ∀ n i, β x n i = β y n i := fun n i => congrFun (h n) i
    refine ⟨fun n => ?_, fun n => ⟨by simpa [β] using h' n 1, by simpa [β] using h' n 2⟩⟩
    have e : (fun m => x.1 m 2) = (fun m => y.1 m 2) := by
      apply ff.injective; funext k; simpa [β] using h' k 0
    exact congrFun e n

theorem AA_top : AA ⊤ = CC E0 := by
  ext x y
  show ((∀ n, x.1 n - y.1 n ∈ (⊤ : Submodule (ZMod 2) V2)) ∧ ∀ n, x.2 n - y.2 n ∈ E0) ↔ ∀ n, β x n - β y n ∈ E0
  simp only [Submodule.mem_top, implies_true, true_and, mem_E0, Pi.sub_apply]
  simp [β]

theorem AA_le_top (W : Submodule (ZMod 2) V2) : AA W ≤ AA ⊤ := AA_mono le_top
theorem CC_bot_le (W : Submodule (ZMod 3) V3) : CC ⊥ ≤ CC W := CC_mono bot_le

theorem AA_sup_u0 (W : Submodule (ZMod 2) V2) : ∃ W', AA (W ⊔ u0) = CC W' := by
  rcases u0_coatom W with h | h
  · exact ⟨⊥, by rw [h, AA_u0]⟩
  · exact ⟨E0, by rw [h, AA_top]⟩

theorem CC_inf_E0 (W : Submodule (ZMod 3) V3) : ∃ W', CC (E0 ⊓ W) = AA W' := by
  rcases E0_atom W with h | h
  · exact ⟨u0, by rw [h, AA_u0]⟩
  · exact ⟨⊤, by rw [h, AA_top]⟩

theorem AA_sup_CC (W : Submodule (ZMod 2) V2) (W' : Submodule (ZMod 3) V3) :
    ∃ W'', AA W ⊔ CC W' = CC W'' := by
  obtain ⟨W1, h1⟩ := AA_sup_u0 W
  refine ⟨W1 ⊔ W', ?_⟩
  have : CC W' = AA u0 ⊔ CC W' := (sup_eq_right.2 (AA_u0 ▸ CC_bot_le W')).symm
  rw [this, ← sup_assoc, ← AA_sup, h1, ← CC_sup]

theorem AA_inf_CC (W : Submodule (ZMod 2) V2) (W' : Submodule (ZMod 3) V3) :
    ∃ W'', AA W ⊓ CC W' = AA W'' := by
  obtain ⟨W1, h1⟩ := CC_inf_E0 W'
  refine ⟨W ⊓ W1, ?_⟩
  have : AA W = AA W ⊓ CC E0 := (inf_eq_left.2 (AA_top ▸ AA_le_top W)).symm
  rw [this, inf_assoc, ← CC_inf, h1, ← AA_inf]

theorem comm_symm {X : Type} {s t : Setoid X} (h : Commutes s t) : Commutes t s := by
  intro x y z h1 h2
  obtain ⟨w, hw1, hw2⟩ := h z y x (s.symm' h2) (t.symm' h1)
  exact ⟨w, s.symm' hw2, t.symm' hw1⟩

theorem AA_CC_comm (W : Submodule (ZMod 2) V2) (W' : Submodule (ZMod 3) V3) :
    Commutes (AA W) (CC W') := by
  intro x y z h1 h2
  have hle : AA u0 ≤ CC W' := AA_u0 ▸ CC_bot_le W'
  rcases u0_coatom W with h | h
  · have hW : AA W ≤ AA u0 := AA_mono (sup_eq_right.1 h)
    exact ⟨z, (CC W').trans' (hle (hW h1)) h2, (AA W).refl' z⟩
  · have hx : (CC E0).r x y := AA_top ▸ AA_le_top W h1
    obtain ⟨v, hv1, hv2⟩ := CC_comm E0 W' x y z hx h2
    have hv2' : (AA u0 ⊔ AA W).r v z := by rw [← AA_sup, sup_comm, h, AA_top]; exact hv2
    obtain ⟨v', hv3, hv4⟩ := comp_of_sup (AA u0) (AA W) (AA_comm W u0) hv2'
    exact ⟨v', (CC W').trans' hv1 (hle hv3), hv4⟩

def SL : Sublattice (Setoid XX) where
  carrier := {s | (∃ W, s = AA W) ∨ (∃ W, s = CC W)}
  supClosed' := by
    rintro a (⟨W1, rfl⟩ | ⟨W1, rfl⟩) b (⟨W2, rfl⟩ | ⟨W2, rfl⟩)
    · exact Or.inl ⟨W1 ⊔ W2, (AA_sup _ _).symm⟩
    · obtain ⟨W, h⟩ := AA_sup_CC W1 W2; exact Or.inr ⟨W, h⟩
    · obtain ⟨W, h⟩ := AA_sup_CC W2 W1; exact Or.inr ⟨W, by rw [sup_comm]; exact h⟩
    · exact Or.inr ⟨W1 ⊔ W2, (CC_sup _ _).symm⟩
  infClosed' := by
    rintro a (⟨W1, rfl⟩ | ⟨W1, rfl⟩) b (⟨W2, rfl⟩ | ⟨W2, rfl⟩)
    · exact Or.inl ⟨W1 ⊓ W2, (AA_inf _ _).symm⟩
    · obtain ⟨W, h⟩ := AA_inf_CC W1 W2; exact Or.inl ⟨W, h⟩
    · obtain ⟨W, h⟩ := AA_inf_CC W2 W1; exact Or.inl ⟨W, by rw [inf_comm]; exact h⟩
    · exact Or.inr ⟨W1 ⊓ W2, (CC_inf _ _).symm⟩

abbrev LL : Type := ↥SL

instance : Finite (Submodule (ZMod 2) V2) :=
  Finite.of_injective (fun W : Submodule (ZMod 2) V2 => (W : Set V2)) SetLike.coe_injective
instance : Finite (Submodule (ZMod 3) V3) :=
  Finite.of_injective (fun W : Submodule (ZMod 3) V3 => (W : Set V3)) SetLike.coe_injective

instance : Finite LL := by
  have : (SL : Set (Setoid XX)) ⊆ Set.range AA ∪ Set.range CC := by
    rintro s (⟨W, rfl⟩ | ⟨W, rfl⟩)
    · exact Or.inl ⟨W, rfl⟩
    · exact Or.inr ⟨W, rfl⟩
  exact ((Set.finite_range AA).union (Set.finite_range CC)).subset this |>.to_subtype

theorem LL_rep : IsLinearRep (fun l : LL => (l : Setoid XX)) := by
  refine ⟨Subtype.val_injective, fun a b => rfl, fun a b => rfl, ?_⟩
  rintro ⟨a, (⟨W1, rfl⟩ | ⟨W1, rfl⟩)⟩ ⟨b, (⟨W2, rfl⟩ | ⟨W2, rfl⟩)⟩
  · exact AA_comm W1 W2
  · exact AA_CC_comm W1 W2
  · exact comm_symm (AA_CC_comm W2 W1)
  · exact CC_comm W1 W2

end OMA.S_mo_461875.Aux
namespace OMA.S_mo_461875.Aux
open OMA.S_mo_461875 OMA.S_mo_461875.Abs OMA.S_mo_461875.QuotP

theorem le_sup2' {K M : Type} [Field K] [AddCommGroup M] [Module K M] {a b v : M}
    (h : ∃ c d : K, c • a + d • b = v) : Submodule.span K {v} ≤ Submodule.span K {a} ⊔ Submodule.span K {b} := by
  obtain ⟨c, d, h⟩ := h; exact Sub.le_sup2 c d h

def mkA (W : Submodule (ZMod 2) V2) : LL := ⟨AA W, Or.inl ⟨W, rfl⟩⟩
noncomputable def mkC (W : Submodule (ZMod 3) V3) : LL := ⟨CC W, Or.inr ⟨W, rfl⟩⟩
abbrev P2 (v : V2) : Submodule (ZMod 2) V2 := Submodule.span (ZMod 2) {v}
abbrev P3 (v : V3) : Submodule (ZMod 3) V3 := Submodule.span (ZMod 3) {v}

theorem mkA_le {W1 W2} (h : W1 ≤ W2) : mkA W1 ≤ mkA W2 := AA_mono h
theorem mkC_le {W1 W2} (h : W1 ≤ W2) : mkC W1 ≤ mkC W2 := CC_mono h
theorem mkA_sup (W1 W2) : mkA W1 ⊔ mkA W2 = mkA (W1 ⊔ W2) := Subtype.ext (AA_sup _ _).symm
theorem mkA_inf (W1 W2) : mkA W1 ⊓ mkA W2 = mkA (W1 ⊓ W2) := Subtype.ext (AA_inf _ _).symm
theorem mkC_sup (W1 W2) : mkC W1 ⊔ mkC W2 = mkC (W1 ⊔ W2) := Subtype.ext (CC_sup _ _).symm
theorem mkC_inf (W1 W2) : mkC W1 ⊓ mkC W2 = mkC (W1 ⊓ W2) := Subtype.ext (CC_inf _ _).symm
theorem mkA_u0 : mkA u0 = mkC ⊥ := Subtype.ext AA_u0
theorem mkA_top : mkA ⊤ = mkC E0 := Subtype.ext AA_top

theorem z0_le (l : LL) : mkA ⊥ ≤ l := by
  rcases l with ⟨_, (⟨W, rfl⟩ | ⟨W, rfl⟩)⟩
  · exact mkA_le bot_le
  · exact (mkA_le bot_le : mkA ⊥ ≤ mkA u0).trans (mkA_u0 ▸ mkC_le bot_le)

theorem top_le_u0_sup : (⊤ : Submodule (ZMod 2) V2) ≤ u0 ⊔ P2 ![0,0,1] := by
  intro v _
  rw [Submodule.mem_sup]
  refine ⟨v - (v 2) • ![0,0,1], ?_, (v 2) • ![0,0,1], Submodule.mem_span_singleton.2 ⟨_, rfl⟩, by abel⟩
  rw [mem_u0]; simp

theorem u0_inf_bot : u0 ⊓ P2 ![0,0,1] ≤ ⊥ := by
  rintro w ⟨h1, h2⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h2
  have h1' : c • ![(0:ZMod 2),0,1] ∈ u0 := h1
  rw [mem_u0] at h1'
  rw [Submodule.mem_bot]; simp at h1'; simp [h1']

theorem p4_le_A : mkA (P2 ![0,0,1]) ≤ mkC E0 := mkA_top ▸ mkA_le le_top

theorem b2_p4 : mkC ⊥ ⊓ mkA (P2 ![0,0,1]) ≤ mkA ⊥ := by
  rw [← mkA_u0, mkA_inf]; exact mkA_le u0_inf_bot

theorem nontriv : (AA (P2 ![0,0,1])) ≠ AA ⊥ := by
  intro h
  have h1 : (AA (P2 ![0,0,1])).r ((fun _ => ![0,0,1]), 0) 0 :=
    ⟨fun n => by simp, fun n => by simp⟩
  rw [h] at h1
  have := h1.1 0
  simp at this

theorem no_finite (B : Type) [Finite B] (ψ : LL → Setoid B) (h : IsLinearRep ψ) : False := by
  have hz : ∀ l, mkA ⊥ ≤ l := z0_le
  have hR := QR_good h hz
  set R := QR ψ (mkA ⊥)
  -- nontriviality
  have hne : ψ (mkA (P2 ![0,0,1])) ≠ ψ (mkA ⊥) := fun e => nontriv (congrArg Subtype.val (h.1 e))
  obtain ⟨x, y, hxy, hn⟩ : ∃ x y, ψ (mkA (P2 ![0,0,1])) x y ∧ ¬ ψ (mkA ⊥) x y := by
    by_contra hc
    push Not at hc
    apply hne; ext a b
    exact ⟨hc a b, psi_mono h (hz _)⟩
  let o : Quotient (ψ (mkA ⊥)) := Quotient.mk _ y
  let t0 : Quotient (ψ (mkA ⊥)) := Quotient.mk _ x
  have ho : R (mkA (P2 ![0,0,1])) t0 o := (QR_mk h hz).2 hxy
  have hto : t0 ≠ o := fun e => hn (Quotient.exact e)
  have k2 := char2 hR (mkA (P2 ![1,0,0])) (mkA (P2 ![0,1,0])) (mkA (P2 ![1,1,0]))
    (mkA (P2 ![0,0,1])) (mkA (P2 ![1,0,1])) (mkA (P2 ![0,1,1])) (mkA (P2 ![1,1,1]))
    (by rw [mkA_sup]; exact mkA_le (le_sup2' (by decide)))
    (by rw [mkA_inf]; exact mkA_le (Sub.inf_bot (by decide)))
    (by rw [mkA_inf]; exact mkA_le (Sub.inf_bot (by decide)))
    (by rw [mkA_inf]; exact mkA_le (Sub.inf_bot (by decide)))
    (by rw [mkA_sup]; exact mkA_le (le_sup2' (by decide)))
    (by rw [mkA_sup]; exact mkA_le (le_sup2' (by decide)))
    (by rw [mkA_sup, mkA_sup, mkA_inf]; exact mkA_le (Sub.inf_le2 (by decide)))
    (by rw [mkA_sup, mkA_sup, mkA_inf]; exact mkA_le (Sub.inf_le2 (by decide)))
    (by rw [mkA_sup, mkA_sup, mkA_inf]; exact mkA_le (Sub.inf_le2 (by decide)))
    (by rw [mkA_sup]; exact mkA_le (le_sup2' (by decide)))
    o t0 ho hto
  have hE0 : E0 = P3 ![1,0,0] := rfl
  have k3 := char3 hR (mkC (P3 ![1,0,0])) (mkC (P3 ![0,1,0])) (mkC (P3 ![1,1,0]))
    (mkC (P3 ![1,2,0])) (mkC (P3 ![0,0,1])) (mkC (P3 ![1,0,1])) (mkC (P3 ![1,0,2]))
    (mkC (P3 ![0,1,1])) (mkC (P3 ![1,2,1])) (mkC ⊥) (mkA (P2 ![0,0,1]))
    (by rw [mkC_sup]; exact mkC_le (le_sup2' (by decide)))
    (by rw [mkC_inf]; exact mkC_le (Sub.inf_bot (by decide)))
    (by rw [mkC_sup]; exact mkC_le (le_sup2' (by decide)))
    (by rw [← hE0, ← mkA_top, ← mkA_u0, mkA_sup]; exact mkA_le top_le_u0_sup)
    (mkC_le bot_le)
    (by
      refine le_trans (le_inf (le_inf inf_le_left (inf_le_right.trans p4_le_A)) inf_le_right) ?_
      rw [mkC_inf]
      refine le_trans (inf_le_inf_right _ (mkC_le (Sub.inf_bot (by decide)) :
        mkC (P3 ![1,2,0] ⊓ P3 ![1,0,0]) ≤ mkC ⊥)) b2_p4)
    (by rw [mkC_sup]; exact mkC_le (le_sup2' (by decide)))
    (by rw [mkC_sup, mkC_sup, mkC_inf]; exact mkC_le (Sub.inf_le2 (by decide)))
    (by rw [mkC_sup, mkC_sup, mkC_inf]; exact mkC_le (Sub.inf_le2 (by decide)))
    (by rw [mkC_sup, mkC_sup, mkC_inf]; exact mkC_le (Sub.inf_le2 (by decide)))
    (by rw [mkC_sup, mkC_sup, mkC_inf]; exact mkC_le (Sub.inf_le2 (by decide)))
    (by rw [mkC_inf]; exact mkC_le (Sub.inf_bot (by decide)))
    (by rw [mkC_inf]; exact mkC_le (Sub.inf_bot (by decide)))
    b2_p4 p4_le_A (mkC_le bot_le) o
  omega

end OMA.S_mo_461875.Aux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_461875.main) := by
  intro h
  obtain ⟨B, hB, ψ, hψ⟩ := h OMA.S_mo_461875.Aux.LL ⟨_, _, OMA.S_mo_461875.Aux.LL_rep⟩
  exact OMA.S_mo_461875.Aux.no_finite B ψ hψ
