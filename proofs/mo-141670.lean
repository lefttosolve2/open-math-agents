import OMAStatements.S_mo_141670

/-
Crux, with the statement namespace open:
∀ (n : ℕ) (d : Data n), Function.Bijective (ev d) →
  ∀ f : C d, IsUnit f ↔ Function.Bijective f.val
-/

open OMA.S_mo_141670

private theorem isUnit_iff_bijective_action {n : ℕ} (d : Data n)
    (h : Function.Bijective (ev d)) (f : C d) :
    IsUnit f ↔ Function.Bijective f.val := by
  let E := Equiv.ofBijective (ev d) h
  rw [IsUnit.isUnit_iff_mulLeft_bijective]
  constructor
  · intro hf
    have hb := (E.bijective.comp hf).comp E.symm.bijective
    convert hb using 1
    funext x
    change f.val x = f.val (E (E.symm x))
    rw [E.apply_symm_apply]
  · intro hf
    have hb := (E.symm.bijective.comp hf).comp E.bijective
    convert hb using 1
    funext g
    change f * g = E.symm (E (f * g))
    rw [E.symm_apply_apply]

private def regularData {n : ℕ} (R : Type) [Ring R] (h : Nat.card R = n) : Data n where
  A := R
  size := h
  point := 1
  ops := Set.range (fun b : R => AddMonoidHom.mulRight b)

private def regularEquiv {n : ℕ} (R : Type) [Ring R] (h : Nat.card R = n) :
    R ≃+* C (regularData R h) where
  toFun a := ⟨AddMonoidHom.mulLeft a, by
    change AddMonoidHom.mulLeft a ∈ Set.centralizer (regularData R h).ops
    rintro _ ⟨b, rfl⟩
    ext x
    exact mul_assoc a x b⟩
  invFun := ev (regularData R h)
  left_inv a := mul_one a
  right_inv f := by
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro x
    change R at x
    let F : AddMonoid.End R := f.val
    let r : AddMonoid.End R := AddMonoidHom.mulRight x
    have hc : r * F = F * r := f.property r ⟨x, rfl⟩
    have hx := congrArg (fun t : AddMonoid.End R => t 1) hc
    change F 1 * x = F (1 * x) at hx
    change F 1 * x = F x
    rwa [one_mul] at hx
  map_mul' a b := by
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro x
    exact mul_assoc a b x
  map_add' a b := by
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro x
    exact add_mul a b x

private theorem target_iff_good {n : ℕ} (R : Type) [Ring R] :
    Target n R ↔ ∃ d : Data n, Good d ∧ Nonempty (R ≃+* C d) := by
  constructor
  · rintro ⟨hs, hl, a, b, hab⟩
    let d := regularData R hs
    let E := regularEquiv R hs
    have hd : Function.Bijective (ev d) := E.symm.bijective
    letI : IsLocalRing R := hl
    refine ⟨d, ⟨hd, ⟨E a, E b, d.point, ?_⟩, ?_⟩, ⟨E⟩⟩
    · change a * (b * 1) ≠ b * (a * 1)
      simpa only [mul_one] using hab
    · intro f
      have hsum : E.symm f + (1 - E.symm f) = 1 := add_sub_cancel _ _
      rcases IsLocalRing.isUnit_or_isUnit_of_add_one hsum with hu | hu
      · left
        apply (isUnit_iff_bijective_action d hd f).mp
        have h : IsUnit (E (E.symm f)) := hu.map E.toMonoidHom
        rwa [E.apply_symm_apply] at h
      · right
        change Function.Bijective (1 - f : C d).val
        apply (isUnit_iff_bijective_action d hd (1 - f)).mp
        have h : IsUnit (E (1 - E.symm f)) := hu.map E.toMonoidHom
        rwa [map_sub, map_one, E.apply_symm_apply] at h
  · rintro ⟨d, ⟨hd, ⟨f, g, x, hx⟩, hu⟩, ⟨E⟩⟩
    have hfg : f * g ≠ g * f := by
      intro h
      exact hx (congrArg (fun t : C d => t.val x) h)
    have hab : E.symm f * E.symm g ≠ E.symm g * E.symm f := by
      rw [← map_mul, ← map_mul]
      exact fun h => hfg (E.symm.injective h)
    letI : Nontrivial R := ⟨⟨_, _, hab⟩⟩
    have hcard : Nat.card (C d) = n :=
      (Nat.card_congr (Equiv.ofBijective (ev d) hd)).trans d.size
    refine ⟨(Nat.card_congr E.toEquiv).trans hcard,
      IsLocalRing.of_isUnit_or_isUnit_one_sub_self ?_, E.symm f, E.symm g, hab⟩
    intro a
    rcases hu (E a) with hb | hb
    · left
      have h := (isUnit_iff_bijective_action d hd (E a)).mpr hb
      have hm : IsUnit (E.symm (E a)) := h.map E.symm.toMonoidHom
      rwa [E.symm_apply_apply] at hm
    · right
      change Function.Bijective (1 - E a : C d).val at hb
      have h := (isUnit_iff_bijective_action d hd (1 - E a)).mpr hb
      have hm : IsUnit (E.symm (1 - E a)) := h.map E.symm.toMonoidHom
      rwa [map_sub, map_one, E.symm_apply_apply] at hm

private theorem iso_iff_conjugate {n : ℕ} (d e : Data n)
    (hd : Function.Bijective (ev d)) (he : Function.Bijective (ev e)) :
    Nonempty (C d ≃+* C e) ↔ Conjugate d e := by
  let D := AddEquiv.ofBijective (ev d) hd
  let E := AddEquiv.ofBijective (ev e) he
  constructor
  · rintro ⟨F⟩
    let u := D.symm.trans (F.toAddEquiv.trans E)
    have hEval (f : C d) : u (ev d f) = ev e (F f) := by
      change E (F (D.symm (D f))) = E (F f)
      rw [D.symm_apply_apply]
    refine ⟨u, ?_, fun f => ⟨F f, ?_⟩⟩
    · calc
        u d.point = u (ev d 1) := rfl
        _ = ev e (F 1) := hEval 1
        _ = e.point := by rw [map_one]; rfl
    · intro x
      obtain ⟨g, rfl⟩ := hd.surjective x
      calc
        u (f.val (ev d g)) = u (ev d (f * g)) := rfl
        _ = ev e (F (f * g)) := hEval _
        _ = ev e (F f * F g) := by rw [map_mul]
        _ = (F f).val (ev e (F g)) := rfl
        _ = (F f).val (u (ev d g)) := by rw [hEval]
  · rintro ⟨u, hp, hu⟩
    let F := D.trans (u.trans E.symm)
    have hEval (f : C d) : ev e (F f) = u (ev d f) :=
      E.apply_symm_apply _
    have hAction (f : C d) (x : d.A) : u (f.val x) = (F f).val (u x) := by
      obtain ⟨g, hg⟩ := hu f
      have hFg : F f = g := he.injective (by
        rw [hEval]
        exact (hg d.point).trans (congrArg g.val hp))
      rw [hFg]
      exact hg x
    refine ⟨{ F with map_mul' := ?_ }⟩
    intro f g
    apply he.injective
    calc
      ev e (F (f * g)) = u (ev d (f * g)) := hEval _
      _ = u (f.val (ev d g)) := rfl
      _ = (F f).val (u (ev d g)) := hAction _ _
      _ = (F f).val (ev e (F g)) := by rw [hEval]
      _ = ev e (F f * F g) := rfl

theorem OMA.solution : type_of% @OMA.S_mo_141670.main := by
  intro n _
  constructor
  · exact target_iff_good
  · intro d e hd he
    exact iso_iff_conjugate d e hd.1 he.1
