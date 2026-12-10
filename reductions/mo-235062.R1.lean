import OMAStatements.S_mo_235062
import Mathlib

/-!
Fix a finite list of collision witnesses for the triples and mark free-group
words that vanish in the intended quotient. At radius `r`, normality, the
collision identities and the unique-product condition on subsets of the
`r`-ball can all be checked using the ball of radius `4 * r + 6`. Compactness
of Boolean markings then gives the quotient group.
-/

namespace OMA.R_mo_235062_R1

private abbrev Letters (a b c : ℕ) := Fin a ⊕ (Fin b ⊕ Fin c)
private abbrev F (a b c : ℕ) := FreeGroup (Letters a b c)
private abbrev Triple (a b c : ℕ) := Fin a × Fin b × Fin c

private structure Pattern (a b c : ℕ) where
  other : Triple a b c → Triple a b c
  different : ∀ t, other t ≠ t

private def leftLetter {a b c : ℕ} (i : Fin a) : F a b c := FreeGroup.of (.inl i)
private def midLetter {a b c : ℕ} (i : Fin b) : F a b c := FreeGroup.of (.inr (.inl i))
private def rightLetter {a b c : ℕ} (i : Fin c) : F a b c := FreeGroup.of (.inr (.inr i))

private def tripleWord {a b c : ℕ} (t : Triple a b c) : F a b c :=
  leftLetter t.1 * midLetter t.2.1 * rightLetter t.2.2

private def Bounded {ι : Type} [DecidableEq ι] (r : ℕ) : Set (FreeGroup ι) :=
  {x | x.norm ≤ r}

private theorem bounded_finite (ι : Type) [Finite ι] [DecidableEq ι] (n : ℕ) :
    (Bounded (ι := ι) n).Finite := by
  exact ((List.finite_length_le (ι × Bool) n).image FreeGroup.mk).subset
    (fun x hx => ⟨x.toWord, hx, FreeGroup.mk_toWord⟩)

private theorem enough {ι : Type} [DecidableEq ι] {r : ℕ} {x : FreeGroup ι} (hx : x.norm ≤ r) :
    x ∈ Bounded (4 * r + 6) := by
  change x.norm ≤ 4 * r + 6
  omega

private theorem div_norm {ι : Type} [DecidableEq ι] (x y : FreeGroup ι) :
    (x / y).norm ≤ x.norm + y.norm := by
  simpa only [div_eq_mul_inv, FreeGroup.norm_inv_eq] using FreeGroup.norm_mul_le x y⁻¹

private theorem triple_norm {a b c : ℕ} (t : Triple a b c) : (tripleWord t).norm ≤ 3 := by
  have h := FreeGroup.norm_mul_le
    (leftLetter (b := b) (c := c) t.1 * midLetter t.2.1) (rightLetter t.2.2)
  have h' := FreeGroup.norm_mul_le (leftLetter (b := b) (c := c) t.1) (midLetter t.2.1)
  simp only [leftLetter, midLetter, rightLetter, FreeGroup.norm_of] at h h'
  unfold tripleWord leftLetter midLetter rightLetter
  omega

private def Separates {ι α : Type} (v : FreeGroup ι → Bool) (f : α → FreeGroup ι) : Prop :=
  ∀ i j, i ≠ j → v (f i / f j) = false

private def CollisionLaws {a b c : ℕ} (p : Pattern a b c) (v : F a b c → Bool) : Prop :=
  (∀ t, v (tripleWord (p.other t) / tripleWord t) = true) ∧
    Separates v leftLetter ∧ Separates v midLetter ∧ Separates v rightLetter

private structure LocalLaws {ι : Type} [DecidableEq ι] (r : ℕ) (v : FreeGroup ι → Bool) : Prop where
  one : v 1 = true
  mul : ∀ x y, x ∈ Bounded r → y ∈ Bounded r → v x = true → v y = true → v (x * y) = true
  inv : ∀ x ∈ Bounded r, v x = true → v x⁻¹ = true
  conj : ∀ x y, x ∈ Bounded r → y ∈ Bounded r → v x = true → v (y * x * y⁻¹) = true
  unique : ∀ A B : Finset (FreeGroup ι), A.Nonempty → B.Nonempty →
    (A : Set (FreeGroup ι)) ⊆ Bounded r → (B : Set (FreeGroup ι)) ⊆ Bounded r →
    ∃ x ∈ A, ∃ y ∈ B, ∀ u ∈ A, ∀ w ∈ B, v ((u * w) / (x * y)) = true →
      v (u / x) = true ∧ v (w / y) = true

private def Profile {a b c : ℕ} (p : Pattern a b c) (r : ℕ) (v : F a b c → Bool) : Prop :=
  CollisionLaws p v ∧ LocalLaws r v

private theorem local_mono {ι : Type} [DecidableEq ι] {v : FreeGroup ι → Bool}
    {m n : ℕ} (hmn : m ≤ n) (h : LocalLaws n v) : LocalLaws m v := by
  have hle : Bounded (ι := ι) m ⊆ Bounded n := fun _ hx => le_trans hx hmn
  exact ⟨h.one, fun x y hx hy => h.mul x y (hle hx) (hle hy),
    fun x hx => h.inv x (hle hx), fun x y hx hy => h.conj x y (hle hx) (hle hy),
    fun A B ha hb hA hB => h.unique A B ha hb (hA.trans hle) (hB.trans hle)⟩

private theorem local_transfer {ι : Type} [DecidableEq ι] {v w : FreeGroup ι → Bool} {r : ℕ}
    (he : Set.EqOn v w (Bounded (4 * r + 6))) (h : LocalLaws r v) : LocalLaws r w := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← he (by simp [Bounded])]
    exact h.one
  · intro x y hx hy vx vy
    have hb : x * y ∈ Bounded (4 * r + 6) := by
      change x.norm ≤ r at hx
      change y.norm ≤ r at hy
      have hm := FreeGroup.norm_mul_le x y
      change (x * y).norm ≤ 4 * r + 6
      omega
    rw [← he hb]
    exact h.mul x y hx hy ((he (enough hx)).trans vx) ((he (enough hy)).trans vy)
  · intro x hx vx
    have hb : x⁻¹ ∈ Bounded (4 * r + 6) := by
      simpa only [Bounded, Set.mem_ofPred_eq, FreeGroup.norm_inv_eq] using enough hx
    rw [← he hb]
    exact h.inv x hx ((he (enough hx)).trans vx)
  · intro x y hx hy vx
    have hb : y * x * y⁻¹ ∈ Bounded (4 * r + 6) := by
      change x.norm ≤ r at hx
      change y.norm ≤ r at hy
      have hm := FreeGroup.norm_mul_le (y * x) y⁻¹
      have hn := FreeGroup.norm_mul_le y x
      rw [FreeGroup.norm_inv_eq] at hm
      change (y * x * y⁻¹).norm ≤ 4 * r + 6
      omega
    rw [← he hb]
    exact h.conj x y hx hy ((he (enough hx)).trans vx)
  · intro A B ha hb hA hB
    obtain ⟨x, hx, y, hy, hu⟩ := h.unique A B ha hb hA hB
    refine ⟨x, hx, y, hy, ?_⟩
    intro u hU t hT ht
    have hxn : x.norm ≤ r := hA hx
    have hyn : y.norm ≤ r := hB hy
    have hun : u.norm ≤ r := hA hU
    have htn : t.norm ≤ r := hB hT
    have hbig : (u * t) / (x * y) ∈ Bounded (4 * r + 6) := by
      have h₀ := div_norm (u * t) (x * y)
      have h₁ := FreeGroup.norm_mul_le u t
      have h₂ := FreeGroup.norm_mul_le x y
      change ((u * t) / (x * y)).norm ≤ 4 * r + 6
      omega
    have hsmall (s z : FreeGroup ι) (hs : s.norm ≤ r) (hz : z.norm ≤ r) :
        s / z ∈ Bounded (4 * r + 6) := by
      have h₀ := div_norm s z
      change (s / z).norm ≤ 4 * r + 6
      omega
    obtain ⟨hux, hty⟩ := hu u hU t hT ((he hbig).trans ht)
    exact ⟨(he (hsmall u x hun hxn)).symm.trans hux, (he (hsmall t y htn hyn)).symm.trans hty⟩

private theorem collision_transfer {a b c r : ℕ} {p : Pattern a b c} {v w : F a b c → Bool}
    (he : Set.EqOn v w (Bounded (4 * r + 6))) (h : CollisionLaws p v) : CollisionLaws p w := by
  have sep {α : Type} {f : α → F a b c} (hn : ∀ i, (f i).norm ≤ 1)
      (hf : Separates v f) : Separates w f := by
    intro i j hij
    have hb : f i / f j ∈ Bounded (4 * r + 6) := by
      have h₀ := div_norm (f i) (f j)
      have h₁ := hn i
      have h₂ := hn j
      change (f i / f j).norm ≤ 4 * r + 6
      omega
    exact (he hb).symm.trans (hf i j hij)
  refine ⟨?_, sep (fun i => by simp [leftLetter, FreeGroup.norm_of]) h.2.1,
    sep (fun i => by simp [midLetter, FreeGroup.norm_of]) h.2.2.1,
    sep (fun i => by simp [rightLetter, FreeGroup.norm_of]) h.2.2.2⟩
  intro t
  have hb : tripleWord (p.other t) / tripleWord t ∈ Bounded (4 * r + 6) := by
    have h₀ := div_norm (tripleWord (p.other t)) (tripleWord t)
    have h₁ := triple_norm (p.other t)
    have h₂ := triple_norm t
    change (tripleWord (p.other t) / tripleWord t).norm ≤ 4 * r + 6
    omega
  exact (he hb).symm.trans (h.1 t)

private def extend {ι : Type} [DecidableEq ι] {n : ℕ}
    (v : Bounded (ι := ι) n → Bool) (x : FreeGroup ι) : Bool :=
  if h : x.norm ≤ n then v ⟨x, h⟩ else false

private def kernel {ι : Type} [DecidableEq ι] (v : FreeGroup ι → Bool)
    (h : ∀ r, LocalLaws r v) : Subgroup (FreeGroup ι) where
  carrier := {x | v x = true}
  one_mem' := (h 0).one
  mul_mem' {x y} hx hy := (h (max x.norm y.norm)).mul x y
    (show x.norm ≤ max x.norm y.norm from le_max_left ..)
    (show y.norm ≤ max x.norm y.norm from le_max_right ..) hx hy
  inv_mem' {x} hx := (h x.norm).inv x (show x.norm ≤ x.norm from le_rfl) hx

private theorem kernel_normal {ι : Type} [DecidableEq ι] (v : FreeGroup ι → Bool)
    (h : ∀ r, LocalLaws r v) : (kernel v h).Normal := by
  constructor
  intro x hx y
  change v x = true at hx
  change v (y * x * y⁻¹) = true
  exact (h (max x.norm y.norm)).conj x y
    (show x.norm ≤ max x.norm y.norm from le_max_left ..)
    (show y.norm ≤ max x.norm y.norm from le_max_right ..) hx

private theorem quotient_eq_mark {ι : Type} [DecidableEq ι] (v : FreeGroup ι → Bool)
    (h : ∀ r, LocalLaws r v) [hn : (kernel v h).Normal] (x y : FreeGroup ι) :
    QuotientGroup.mk' (kernel v h) x = QuotientGroup.mk' (kernel v h) y ↔ v (x / y) = true := by
  change (x : FreeGroup ι ⧸ kernel v h) = (y : FreeGroup ι ⧸ kernel v h) ↔ x / y ∈ kernel v h
  exact QuotientGroup.eq_iff_div_mem

private theorem quotient_unique {ι : Type} [DecidableEq ι] (v : FreeGroup ι → Bool)
    (h : ∀ r, LocalLaws r v) [hn : (kernel v h).Normal] : UniqueProds (FreeGroup ι ⧸ kernel v h) := by
  classical
  let q := QuotientGroup.mk' (kernel v h)
  obtain ⟨lift, hlift⟩ := (QuotientGroup.mk'_surjective (kernel v h)).hasRightInverse
  constructor
  intro A B hA hB
  let A' := A.image lift
  let B' := B.image lift
  let r := max (A'.sup FreeGroup.norm) (B'.sup FreeGroup.norm)
  have hbA : (A' : Set (FreeGroup ι)) ⊆ Bounded r := fun _ hx =>
    (Finset.le_sup (f := FreeGroup.norm) hx).trans (le_max_left ..)
  have hbB : (B' : Set (FreeGroup ι)) ⊆ Bounded r := fun _ hx =>
    (Finset.le_sup (f := FreeGroup.norm) hx).trans (le_max_right ..)
  obtain ⟨x, hx, y, hy, hxy⟩ := (h r).unique A' B' (hA.image lift) (hB.image lift) hbA hbB
  obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hy
  refine ⟨x₀, hx₀, y₀, hy₀, ?_⟩
  intro u w hu hw he
  have hu' := Finset.mem_image_of_mem lift hu
  have hw' := Finset.mem_image_of_mem lift hw
  have he' : q (lift u * lift w) = q (lift x₀ * lift y₀) := by
    rw [map_mul, map_mul]
    have hq (z : FreeGroup ι ⧸ kernel v h) : q (lift z) = z := hlift z
    simpa only [hq] using he
  obtain ⟨hux, hwy⟩ := hxy (lift u) hu' (lift w) hw' ((quotient_eq_mark v h _ _).mp he')
  have e₁ := (quotient_eq_mark v h _ _).mpr hux
  have e₂ := (quotient_eq_mark v h _ _).mpr hwy
  exact ⟨(hlift u).symm.trans (e₁.trans (hlift x₀)), (hlift w).symm.trans (e₂.trans (hlift y₀))⟩

private theorem quotient_failure {a b c : ℕ} (p : Pattern a b c) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (v : F a b c → Bool) (h : ∀ r, LocalLaws r v) (hp : CollisionLaws p v)
    [hn : (kernel v h).Normal] : ¬ OMA.S_mo_235062.UniqueTripleProds (F a b c ⧸ kernel v h) := by
  classical
  let q := QuotientGroup.mk' (kernel v h)
  let l (i : Fin a) := q (leftLetter i)
  let m (i : Fin b) := q (midLetter i)
  let r (i : Fin c) := q (rightLetter i)
  have injective_of_separation {α : Type} {f : α → F a b c} (hf : Separates v f) :
      Function.Injective (q ∘ f) := by
    intro i j he
    by_contra hij
    exact Bool.false_ne_true ((hf i j hij).symm.trans ((quotient_eq_mark v h _ _).mp he))
  have hl : Function.Injective l := injective_of_separation hp.2.1
  have hm : Function.Injective m := injective_of_separation hp.2.2.1
  have hr : Function.Injective r := injective_of_separation hp.2.2.2
  let A := Finset.univ.image l
  let B := Finset.univ.image m
  let C := Finset.univ.image r
  have hA : A.Nonempty := ⟨l ⟨0, ha⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hB : B.Nonempty := ⟨m ⟨0, hb⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hC : C.Nonempty := ⟨r ⟨0, hc⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  intro hu
  obtain ⟨x, hx, y, hy, z, hz, hxyz⟩ := hu A B C hA hB hC
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
  let t : Triple a b c := (i, j, k)
  let t' := p.other t
  have heq : l t'.1 * m t'.2.1 * r t'.2.2 = l i * m j * r k := by
    have he := (quotient_eq_mark v h _ _).mpr (hp.1 t)
    simpa only [tripleWord, map_mul] using he
  obtain ⟨e₁, e₂, e₃⟩ := hxyz (l t'.1) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    (m t'.2.1) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    (r t'.2.2) (Finset.mem_image_of_mem _ (Finset.mem_univ _)) heq
  exact p.different t (Prod.ext (hl e₁) (Prod.ext (hm e₂) (hr e₃)))

private def FiniteProfiles : Prop := ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ ∃ p : Pattern a b c,
  ∀ r : ℕ, ∃ v : Bounded (ι := Letters a b c) (4 * r + 6) → Bool,
    Profile p r (extend v)

private noncomputable def mark {ι G : Type} [Group G] (f : FreeGroup ι →* G) :
    FreeGroup ι → Bool := by
  classical
  exact fun x => decide (f x = 1)

private theorem mark_true {ι G : Type} [Group G] (f : FreeGroup ι →* G) (x : FreeGroup ι) :
    mark f x = true ↔ f x = 1 := by
  classical
  simp [mark]

private theorem mark_div {ι G : Type} [Group G] (f : FreeGroup ι →* G) (x y : FreeGroup ι) :
    mark f (x / y) = true ↔ f x = f y := by
  rw [mark_true, map_div, div_eq_one]

private theorem laws_of_hom {ι G : Type} [DecidableEq ι] [Group G] (f : FreeGroup ι →* G)
    (hu : UniqueProds G) (r : ℕ) : LocalLaws r (mark f) := by
  classical
  refine ⟨(mark_true f 1).mpr (map_one f), ?_, ?_, ?_, ?_⟩
  · intro x y _ _ hx hy
    exact (mark_true f _).mpr (by rw [map_mul, (mark_true f x).mp hx, (mark_true f y).mp hy, one_mul])
  · intro x _ hx
    exact (mark_true f _).mpr (by rw [map_inv, (mark_true f x).mp hx, inv_one])
  · intro x y _ _ hx
    exact (mark_true f _).mpr (by rw [map_mul, map_mul, map_inv, (mark_true f x).mp hx, mul_one, mul_inv_cancel])
  · intro A B hA hB _ _
    obtain ⟨a, ha, b, hb, hab⟩ := hu.uniqueMul_of_nonempty (hA.image f) (hB.image f)
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    refine ⟨x, hx, y, hy, ?_⟩
    intro u hu' w hw he
    have he' : f u * f w = f x * f y := by
      simpa only [map_mul] using (mark_div f (u * w) (x * y)).mp he
    obtain ⟨hux, hwy⟩ := hab (Finset.mem_image_of_mem f hu') (Finset.mem_image_of_mem f hw) he'
    exact ⟨(mark_div f u x).mpr hux, (mark_div f w y).mpr hwy⟩

/-- A counterexample supplies finite test witnesses at all radii for one fixed pattern. -/
private theorem profiles_of_counterexample {G : Type} [Group G] (hu : UniqueProds G)
    (ht : ¬ OMA.S_mo_235062.UniqueTripleProds G) : FiniteProfiles := by
  classical
  unfold OMA.S_mo_235062.UniqueTripleProds at ht
  push Not at ht
  obtain ⟨A, B, C, hA, hB, hC, hcoll⟩ := ht
  let a := A.card
  let b := B.card
  let c := C.card
  let l := A.equivFin.symm
  let m := B.equivFin.symm
  let z := C.equivFin.symm
  let eval : Letters a b c → G := Sum.elim (fun i => (l i).1)
    (Sum.elim (fun j => (m j).1) (fun k => (z k).1))
  let f : F a b c →* G := FreeGroup.lift eval
  have hleft (i : Fin a) : f (leftLetter i) = (l i).1 := FreeGroup.lift_apply_of
  have hmid (j : Fin b) : f (midLetter j) = (m j).1 := FreeGroup.lift_apply_of
  have hright (k : Fin c) : f (rightLetter k) = (z k).1 := FreeGroup.lift_apply_of
  have hprod (t : Triple a b c) : f (tripleWord t) = (l t.1).1 * (m t.2.1).1 * (z t.2.2).1 := by
    simp only [tripleWord, map_mul, hleft, hmid, hright]
  have hpat (t : Triple a b c) : ∃ t' : Triple a b c, t' ≠ t ∧ f (tripleWord t') = f (tripleWord t) := by
    obtain ⟨x, hx, y, hy, w, hw, he, hn⟩ := hcoll _ (l t.1).2 _ (m t.2.1).2 _ (z t.2.2).2
    let t' : Triple a b c := (A.equivFin ⟨x, hx⟩, B.equivFin ⟨y, hy⟩, C.equivFin ⟨w, hw⟩)
    have hxl : (l t'.1).1 = x := congrArg Subtype.val (A.equivFin.symm_apply_apply ⟨x, hx⟩)
    have hym : (m t'.2.1).1 = y := congrArg Subtype.val (B.equivFin.symm_apply_apply ⟨y, hy⟩)
    have hwz : (z t'.2.2).1 = w := congrArg Subtype.val (C.equivFin.symm_apply_apply ⟨w, hw⟩)
    refine ⟨t', ?_, by rw [hprod, hprod, hxl, hym, hwz]; exact he⟩
    intro hEq
    rw [hEq] at hxl hym hwz
    exact hn hxl.symm hym.symm hwz.symm
  choose other hd he using hpat
  let p : Pattern a b c := ⟨other, hd⟩
  have hsep {α : Type} {s : α → F a b c} (hs : Function.Injective (f ∘ s)) : Separates (mark f) s := by
    intro i j hij
    cases h : mark f (s i / s j)
    · rfl
    · exact (hij (hs ((mark_div f _ _).mp h))).elim
  have hmark : CollisionLaws p (mark f) := by
    refine ⟨fun t => (mark_div f _ _).mpr (he t), hsep ?_, hsep ?_, hsep ?_⟩
    · intro i j hij
      exact l.injective (Subtype.ext ((hleft i).symm.trans (hij.trans (hleft j))))
    · intro i j hij
      exact m.injective (Subtype.ext ((hmid i).symm.trans (hij.trans (hmid j))))
    · intro i j hij
      exact z.injective (Subtype.ext ((hright i).symm.trans (hij.trans (hright j))))
  refine ⟨a, b, c, Finset.card_pos.mpr hA, Finset.card_pos.mpr hB, Finset.card_pos.mpr hC, p, ?_⟩
  intro r
  let v : Bounded (ι := Letters a b c) (4 * r + 6) → Bool := fun x => mark f x.1
  have hagree : Set.EqOn (mark f) (extend v) (Bounded (4 * r + 6)) := by
    intro x hx
    change x.norm ≤ 4 * r + 6 at hx
    simp only [extend, dif_pos hx, v]
  exact ⟨v, collision_transfer hagree hmark, local_transfer hagree (laws_of_hom f hu r)⟩

/-- Propositional compactness for a decreasing sequence of finite-coordinate conditions. -/
def H1 : Prop := ∀ (ι : Type) (P : ℕ → (ι → Bool) → Prop) (S : ℕ → Set ι),
  (∀ n, (S n).Finite) →
  (∀ n v w, Set.EqOn v w (S n) → (P n v ↔ P n w)) →
  (∀ m n, m ≤ n → ∀ v, P n v → P m v) →
  (∀ n, ∃ v, P n v) → ∃ v, ∀ n, P n v

/-- A fixed finite collision pattern whose radius tests are all satisfiable.
Each test asks for a Boolean marking on the finite ball of radius `4 * r + 6`. -/
def H2 : Prop := FiniteProfiles

theorem main : H1 → H2 → type_of% @OMA.S_mo_235062.main := by
  intro hcompact hfinite
  obtain ⟨a, b, c, ha, hb, hc, p, hp⟩ := hfinite
  obtain ⟨v, hv⟩ := hcompact (F a b c) (Profile p) (fun r => Bounded (4 * r + 6))
    (fun r => bounded_finite (Letters a b c) _) (fun r v w he =>
      ⟨fun h => ⟨collision_transfer he h.1, local_transfer he h.2⟩,
        fun h => ⟨collision_transfer he.symm h.1, local_transfer he.symm h.2⟩⟩)
    (fun m n h v hv => ⟨hv.1, local_mono h hv.2⟩)
    (fun r => let ⟨v, hv⟩ := hp r; ⟨extend v, hv⟩)
  have laws (r : ℕ) := (hv r).2
  letI : (kernel v laws).Normal := kernel_normal v laws
  exact ⟨F a b c ⧸ kernel v laws, inferInstance, quotient_unique v laws,
    quotient_failure p ha hb hc v laws (hv 0).1⟩

/-- Conditional on propositional compactness, the finite-radius test is exact. -/
private theorem profiles_iff_counterexample (hc : H1) :
    H2 ↔ type_of% @OMA.S_mo_235062.main :=
  ⟨main hc, fun ⟨_, _, hu, ht⟩ => profiles_of_counterexample hu ht⟩

end OMA.R_mo_235062_R1
