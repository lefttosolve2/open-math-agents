import OMAStatements.S_mo_119681

open scoped BigOperators
open OMA.S_mo_119681
namespace OMA.MO119681

def discreteGroup (Q : Type) [Group Q] [Finite Q] : ProfiniteGrp.{0} := by
  letI : TopologicalSpace Q := ⊥
  letI : DiscreteTopology Q := ⟨rfl⟩
  exact ProfiniteGrp.of Q

def discreteHom {Q : ProfiniteGrp.{0}} [Finite Q] {R : ProfiniteGrp.{0}} (f : Q →* R) : Q →ₜ* R :=
  ⟨f, continuous_of_discreteTopology⟩

lemma finiteProP {p : ℕ} {Q : ProfiniteGrp.{0}} [Finite Q] (hQ : IsPGroup p Q) :
    ProP p Q := by
  intro x y h
  exact ⟨Q, inferInstance, hQ, ContinuousMonoidHom.id Q, h⟩

lemma prodP {p : ℕ} [Fact p.Prime] {Q R : Type} [Group Q] [Group R]
    [Finite Q] [Finite R] (hQ : IsPGroup p Q) (hR : IsPGroup p R) :
    IsPGroup p (Q × R) := by
  obtain ⟨i, hi⟩ := hQ.exists_card_eq
  obtain ⟨j, hj⟩ := hR.exists_card_eq
  exact IsPGroup.iff_card.mpr ⟨i+j, by rw [Nat.card_prod, hi, hj, pow_add]⟩

def shift {Q : Type} [Group Q] (p : ℕ) : Q →* MulAut (Multiplicative (Q → ZMod p)) where
  toFun g := {
    toFun := fun f => Multiplicative.ofAdd (fun x => f.toAdd (g⁻¹ * x))
    invFun := fun f => Multiplicative.ofAdd (fun x => f.toAdd (g * x))
    left_inv := by intro f; show (fun x => f.toAdd (g⁻¹ * (g * x))) = f.toAdd; funext x; simp
    right_inv := by intro f; show (fun x => f.toAdd (g * (g⁻¹ * x))) = f.toAdd; funext x; simp
    map_mul' := by intros; rfl }
  map_one' := by
    apply MulEquiv.ext
    intro f
    show (fun x => f.toAdd ((1 : Q)⁻¹ * x)) = f.toAdd
    funext x
    simp
  map_mul' := by
    intro g h
    apply MulEquiv.ext
    intro f
    show (fun x => f.toAdd ((g * h)⁻¹ * x)) = (fun x => f.toAdd (h⁻¹ * (g⁻¹ * x)))
    funext x
    simp [mul_assoc]

abbrev W (p : ℕ) (Q : Type) [Group Q] := Multiplicative (Q → ZMod p) ⋊[shift p] Q

lemma wreathFinite (p : ℕ) [NeZero p] (Q : Type) [Group Q] [Finite Q] : Finite (W p Q) :=
  Finite.of_equiv _ SemidirectProduct.equivProd.symm

lemma wreathP {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [Finite Q] (hp : IsPGroup p Q) :
    IsPGroup p (W p Q) := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let := wreathFinite p Q
  obtain ⟨k, hk⟩ := hp.exists_card_eq
  have h : Nat.card (Q → ZMod p) = p ^ Nat.card Q := by
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := ZMod p), ZMod.card]
  apply IsPGroup.iff_card.mpr
  refine ⟨Nat.card Q + k, ?_⟩
  rw [Nat.card_congr (SemidirectProduct.equivProd (φ := shift (Q := Q) p)), Nat.card_prod, pow_add]
  exact congrArg₂ (· * ·) h hk

def cosetEquiv {Q : Type} [Group Q] (L : Subgroup Q) (r : Q ⧸ L → Q)
    (hr : ∀ u, (r u : Q ⧸ L) = u) : Q ≃ (Q ⧸ L) × L where
  toFun x := (↑x, ⟨(r ↑x)⁻¹ * x, QuotientGroup.eq.mp (hr ↑x)⟩)
  invFun u := r u.1 * u.2
  left_inv x := by simp
  right_inv u := by
    have h : ((r u.1 * (u.2 : Q) : Q) : Q ⧸ L) = u.1 :=
      (QuotientGroup.mk_mul_of_mem _ u.2.property).trans (hr u.1)
    apply Prod.ext
    · exact h
    · apply Subtype.ext
      change (r ↑(r u.1 * (u.2 : Q)))⁻¹ * (r u.1 * u.2) = (u.2 : Q)
      rw [h, inv_mul_cancel_left]

lemma sumInvariant {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [Fintype Q]
    (hp : IsPGroup p Q) {a : Q} (ha : a ≠ 1) (f : Q → ZMod p)
    (hf : ∀ x, f (a⁻¹ * x) = f x) : ∑ x, f x = 0 := by
  classical
  let K : Subgroup Q := {
    carrier := {g | ∀ x, f (g * x) = f x}
    one_mem' := by intro x; simp
    mul_mem' := by intro g h hg hh x; rw [mul_assoc, hg, hh]
    inv_mem' := by intro g hg x; simpa using (hg (g⁻¹ * x)).symm }
  have haK : a ∈ K := by simpa using K.inv_mem (show a⁻¹ ∈ K from hf)
  let L := Subgroup.zpowers a
  have hL : L ≤ K := Subgroup.zpowers_le.mpr haK
  let := Fintype.ofFinite (Q ⧸ L)
  let := Fintype.ofFinite L
  let e : Q ≃ (Q ⧸ L) × L := cosetEquiv L Quotient.out Quotient.out_eq'
  have hd : p ∣ Fintype.card L := by
    rw [← Nat.card_eq_fintype_card, Nat.card_zpowers]
    obtain ⟨k, hk⟩ := hp.exists_orderOf_eq_pow a
    cases k with
    | zero => exact (ha (orderOf_eq_one_iff.mp (by simpa using hk))).elim
    | succ k => rw [hk, pow_succ]; exact dvd_mul_left p (p ^ k)
  calc
    ∑ x, f x = ∑ x : Q, f x⁻¹ := Fintype.sum_equiv (Equiv.inv Q) _ _ (by intro x; simp)
    _ = ∑ u : (Q ⧸ L) × L, f ((u.1.out : Q)⁻¹) := by
      apply Fintype.sum_equiv e
      intro x
      have hh := e.symm_apply_apply x
      change (e x).1.out * ((e x).2 : Q) = x at hh
      conv_lhs => rw [← hh, mul_inv_rev]
      exact (hL (L.inv_mem (e x).2.property)) _
    _ = 0 := by
      rw [Fintype.sum_prod_type]
      have hz : (Fintype.card L : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
      simp [nsmul_eq_mul, hz]

section
variable {Q : Type} [Group Q] {p : ℕ}

def flux (H : Subgroup Q) [Fintype H] (f : Q → ZMod p) (x : Q) : ZMod p :=
  ∑ y : H, f (x * y)

def zeroFlux (p : ℕ) (H : Subgroup Q) [Fintype H] : Subgroup (W p Q) where
  carrier := {w | ∀ x, flux H w.left.toAdd x = 0}
  one_mem' := by intro x; change (∑ _y : H, (0 : ZMod p)) = 0; simp
  mul_mem' := by
    intro w v hw hv x
    change (∑ y : H, (w.left.toAdd (x * y) + v.left.toAdd (w.right⁻¹ * (x * y)))) = 0
    rw [Finset.sum_add_distrib, show (∑ y : H, w.left.toAdd (x * y)) = 0 from hw x]
    simpa only [zero_add, ← mul_assoc, flux] using hv (w.right⁻¹ * x)
  inv_mem' := by
    intro w hw x
    change (∑ y : H, -w.left.toAdd (w.right⁻¹⁻¹ * (x * y))) = 0
    rw [Finset.sum_neg_distrib]
    simpa only [inv_inv, ← mul_assoc, neg_eq_zero, flux] using hw (w.right * x)

def delta [DecidableEq Q] (p : ℕ) (u x : Q) : ZMod p := if x = u then 1 else 0

lemma delta_shift [DecidableEq Q] (g u x : Q) : delta p u (g⁻¹ * x) = delta p (g * u) x := by
  simp only [delta, inv_mul_eq_iff_eq_mul]

def twist (p : ℕ) [DecidableEq Q] : Q →* W p Q where
  toFun g := ⟨Multiplicative.ofAdd (fun x => delta p 1 x - delta p g x), g⟩
  map_one' := by
    apply SemidirectProduct.ext
    · show (fun x => delta p 1 x - delta p 1 x) = (fun _ => 0); funext x; simp
    · rfl
  map_mul' := by
    intro g h
    apply SemidirectProduct.ext
    · show (fun x => delta p 1 x - delta p (g * h) x) =
        (fun x => delta p 1 x - delta p g x + (delta p 1 (g⁻¹ * x) - delta p h (g⁻¹ * x)))
      funext x
      simp only [delta_shift, mul_one]
      abel
    · rfl

open Classical in
lemma flux_delta [DecidableEq Q] (H : Subgroup Q) [Fintype H] (u x : Q) :
    flux H (delta p u) x = if x⁻¹ * u ∈ H then 1 else 0 := by
  classical
  unfold flux delta
  have hEq (v : H) : x * (v : Q) = u ↔ (v : Q) = x⁻¹ * u := by
    constructor
    · intro h; rw [← h, inv_mul_cancel_left]
    · intro h; rw [h, mul_inv_cancel_left]
  simp only [hEq]
  split_ifs with h
  · let y : H := ⟨x⁻¹ * u, h⟩
    have he (v : H) : ((v : Q) = x⁻¹ * u) ↔ v = y := by
      change (v : Q) = (y : Q) ↔ v = y
      exact ⟨Subtype.ext, congrArg Subtype.val⟩
    simp [he]
  · have he (v : H) : (v : Q) ≠ x⁻¹ * u := fun e => h (e ▸ v.property)
    simp [he]

lemma twist_mem [DecidableEq Q] (H : Subgroup Q) [Fintype H] (g : H) :
    twist p (g : Q) ∈ zeroFlux p H := by
  classical
  intro x
  change (∑ y : H, (delta p 1 (x * y) - delta p (g : Q) (x * y))) = 0
  rw [Finset.sum_sub_distrib]
  change flux H (delta p 1) x - flux H (delta p g) x = 0
  rw [flux_delta, flux_delta, mul_one]
  have he : x⁻¹ * (g : Q) ∈ H ↔ x⁻¹ ∈ H := by
    constructor
    · intro h; simpa using H.mul_mem h (H.inv_mem g.property)
    · intro h; exact H.mul_mem h g.property
  rw [he, sub_self]

lemma inr_mem (H : Subgroup Q) [Fintype H] (g : Q) :
    (SemidirectProduct.inr g : W p Q) ∈ zeroFlux p H := by
  intro x
  change (∑ _y : H, (0 : ZMod p)) = 0
  simp

lemma centralizer_test [Fact p.Prime] [DecidableEq Q] (hp : IsPGroup p Q)
    (H : Subgroup Q) [Fintype H] (a : H) (ha : a ≠ 1) (w : zeroFlux p H)
    (hc : Commute (w : W p Q) (twist p (a : Q))) : (w : W p Q).right ∈ H := by
  classical
  let g := (w : W p Q).right
  let v := (w : W p Q).left.toAdd
  let f (x : Q) := v x - (delta p 1 x - delta p g x)
  have hf (x : Q) : f ((a : Q)⁻¹ * x) = f x := by
    have he := congrArg (fun t : W p Q => t.left.toAdd x) hc.eq
    change v x + (delta p 1 (g⁻¹ * x) - delta p (a : Q) (g⁻¹ * x)) =
      delta p 1 x - delta p (a : Q) x + v ((a : Q)⁻¹ * x) at he
    have hc' : g * (a : Q) = (a : Q) * g := congrArg SemidirectProduct.right hc.eq
    simp only [delta_shift, mul_one, hc'] at he
    unfold f
    simp only [delta_shift, mul_one]
    linear_combination -he
  have hz := sumInvariant (hp.to_subgroup H) ha (fun y : H => f y) (fun y => hf y)
  change (∑ y : H, (v y - (delta p (1 : Q) (y : Q) - delta p g (y : Q)))) = 0 at hz
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hz
  have hs (u : Q) : (∑ y : H, delta p u y) = if u ∈ H then 1 else 0 := by
    simpa [flux] using (flux_delta (p := p) H u 1)
  have hv : (∑ y : H, v y) = 0 := by
    simpa [flux, v] using w.property 1
  by_contra hn
  change g ∉ H at hn
  rw [hv, hs, hs, if_pos H.one_mem, if_neg hn, sub_zero, zero_sub, neg_eq_zero] at hz
  exact one_ne_zero hz

end

section
variable {p n : ℕ} {F : Fin n → ProfiniteGrp.{0}} {G : ProfiniteGrp.{0}}
  {ι : ∀ k, F k →ₜ* G}

lemma extend (hC : Coproduct p F G ι) {Y : ProfiniteGrp.{0}} (hy : ProP p Y)
    (m : ∀ k, F k →ₜ* Y) : ∃ f : G →ₜ* Y, ∀ k x, f (ι k x) = m k x := by
  obtain ⟨f, hf⟩ := (hC Y hy).surjective m
  exact ⟨f, fun k x => DFunLike.congr_fun (congrFun hf k) x⟩

lemma unique (hC : Coproduct p F G ι) {Y : ProfiniteGrp.{0}} (hy : ProP p Y)
    (f g : G →ₜ* Y) (hh : ∀ k x, f (ι k x) = g (ι k x)) : f = g :=
  (hC Y hy).injective (funext fun k => ContinuousMonoidHom.ext (hh k))

lemma finite_test [Fact p.Prime] (hC : Coproduct p F G ι) {Q : ProfiniteGrp.{0}} [Finite Q]
    (hp : IsPGroup p Q) (q : G →ₜ* Q) (H : Subgroup Q) (j : Fin n)
    (hH : ∀ x, q (ι j x) ∈ H) (a : F j) (ha : q (ι j a) ≠ 1) (z : G)
    (hc : Commute z (ι j a)) : q z ∈ H := by
  classical
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let := Fintype.ofFinite H
  let := wreathFinite p Q
  let S := zeroFlux p H
  let Y := discreteGroup S
  let : Finite Y := show Finite S from inferInstance
  let B := ProfiniteGrp.of H
  have hy : ProP p Y := finiteProP ((wreathP hp).to_subgroup S)
  let qj : F j →ₜ* B :=
    ⟨(q.comp (ι j)).toMonoidHom.codRestrict H hH, (q.comp (ι j)).continuous.subtype_mk _⟩
  let special : B →ₜ* Y := discreteHom (Q := B) (R := Y)
    (((twist p).comp H.subtype).codRestrict S (twist_mem H))
  let ordinary : Q →ₜ* Y := discreteHom (Q := Q) (R := Y)
    (SemidirectProduct.inr.codRestrict S (inr_mem H))
  let m (k : Fin n) : F k →ₜ* Y :=
    if e : j = k then e ▸ (special.comp qj) else ordinary.comp (q.comp (ι k))
  obtain ⟨f, hf⟩ := extend hC hy m
  let π : Y →ₜ* Q := discreteHom (Q := Y) (R := Q) (SemidirectProduct.rightHom.comp S.subtype)
  have hq : π.comp f = q := by
    apply unique hC (finiteProP hp)
    intro k x
    change π (f (ι k x)) = q (ι k x)
    rw [hf]
    by_cases e : j = k
    · subst k
      simp only [m, dif_pos rfl]
      rfl
    · simp only [m, dif_neg e]
      rfl
  have hfa : S.subtype (f (ι j a)) = twist p (q (ι j a)) := by
    rw [hf]
    simp only [m, dif_pos rfl]
    rfl
  have hw : Commute (S.subtype (f z)) (twist p (q (ι j a))) := by
    rw [← hfa]
    exact (hc.map f).map S.subtype
  have hz := centralizer_test hp H (qj a) (fun h => ha (congrArg Subtype.val h)) (f z) hw
  change (π.comp f) z ∈ H at hz
  rwa [hq] at hz

end
end OMA.MO119681

open OMA.MO119681 in
theorem OMA.solution : type_of% @OMA.S_mo_119681.main := by
  intro p _ n F G ι hF hG hC j a ha z
  classical
  let rs (k : Fin n) : F k →ₜ* F j :=
    if e : j = k then e ▸ (ContinuousMonoidHom.id (F j)) else 1
  obtain ⟨r, hr⟩ := extend hC (hF j) rs
  have hrj (x : F j) : r (ι j x) = x := by simpa [rs] using hr j x
  have hι : Function.Injective (ι j) := fun x y h => by simpa only [hrj] using congrArg r h
  constructor
  · intro hc
    have hb := hc.map r
    rw [hrj] at hb
    refine ⟨r z, ?_, hb⟩
    by_contra h
    obtain ⟨R, _, hpR, u, hu⟩ := hG (ι j a) 1 (fun e => ha (hι (e.trans (map_one (ι j)).symm)))
    obtain ⟨T, _, hpT, v, hv⟩ := hG z (ι j (r z)) (Ne.symm h)
    let Q := ProfiniteGrp.of (R × (T × T))
    have hpQ : IsPGroup p Q := prodP hpR (prodP hpT hpT)
    let q : G →ₜ* Q := u.prod (v.prod (v.comp ((ι j).comp r)))
    let H : Subgroup Q := (q.comp (ι j)).toMonoidHom.range
    have hH (x : F j) : q (ι j x) ∈ H := ⟨x, rfl⟩
    have hqa : q (ι j a) ≠ 1 := by
      intro h'
      apply hu
      exact (congrArg (fun y : Q => y.1) h').trans (map_one u).symm
    obtain ⟨x, hx⟩ := finite_test hC hpQ q H j hH a hqa z hc
    change q (ι j x) = q z at hx
    have hx' := congrArg (fun y : Q => y.2) hx
    change (v (ι j x), v (ι j (r (ι j x)))) = (v z, v (ι j (r z))) at hx'
    rw [hrj] at hx'
    exact hv ((congrArg Prod.fst hx').symm.trans (congrArg Prod.snd hx'))
  · rintro ⟨b, rfl, hb⟩
    exact hb.map (ι j)
