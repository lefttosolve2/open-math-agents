import OMAStatements.S_mo_141670

open OMA.S_mo_141670

namespace OMA.P_mo_141670

variable {n : ℕ}

abbrev regularData (R : Type) [Ring R] (h : Nat.card R = n) : Data n where
  A := R
  size := h
  point := 1
  ops := Set.range (AddMonoidHom.mulRight : R → AddMonoid.End R)

def regularMap (R : Type) [Ring R] (h : Nat.card R = n) : R →+* C (regularData R h) where
  toFun a := ⟨AddMonoidHom.mulLeft a, by
    apply Subring.mem_centralizer_iff.mpr
    rintro _ ⟨b, rfl⟩
    ext x
    exact mul_assoc a x b⟩
  map_zero' := by
    apply Subtype.ext
    ext x
    exact zero_mul x
  map_one' := by
    apply Subtype.ext
    ext x
    exact one_mul x
  map_add' a b := by
    apply Subtype.ext
    ext x
    exact add_mul a b x
  map_mul' a b := by
    apply Subtype.ext
    ext x
    exact mul_assoc a b x

lemma regular_eval {R : Type} [Ring R] (h : Nat.card R = n) (a : R) :
    ev (regularData R h) (regularMap R h a) = a := mul_one a

lemma regularMap_bijective {R : Type} [Ring R] (h : Nat.card R = n) :
    Function.Bijective (regularMap R h) := by
  constructor
  · intro a b hab
    calc
      a = ev (regularData R h) (regularMap R h a) := (regular_eval h a).symm
      _ = ev (regularData R h) (regularMap R h b) := congrArg _ hab
      _ = b := regular_eval h b
  · intro f
    refine ⟨f.val 1, Subtype.ext (AddMonoidHom.ext ?_)⟩
    intro x
    have hc := Subring.mem_centralizer_iff.mp f.property
      (AddMonoidHom.mulRight x) ⟨x, rfl⟩
    have hx := DFunLike.congr_fun hc (1 : R)
    change f.val 1 * x = f.val (1 * x) at hx
    change f.val 1 * x = f.val x
    simpa only [one_mul] using hx

lemma unit_iff_action {d : Data n} (hd : Function.Bijective (ev d)) (f : C d) :
    IsUnit f ↔ Function.Bijective f.val := by
  rw [IsUnit.isUnit_iff_mulLeft_bijective,
    ← hd.of_comp_iff' (f * ·), ← Function.Bijective.of_comp_iff f.val hd]
  rfl

lemma noncomm_iff (d : Data n) :
    (∃ f g : C d, f * g ≠ g * f) ↔
      ∃ f g : C d, ∃ x : d.A, f.val (g.val x) ≠ g.val (f.val x) := by
  classical
  constructor
  · rintro ⟨f, g, h⟩
    refine ⟨f, g, ?_⟩
    by_contra hn
    push_neg at hn
    exact h (Subtype.ext (AddMonoidHom.ext hn))
  · rintro ⟨f, g, x, h⟩
    exact ⟨f, g, fun he => h (congrArg (fun z : C d => z.val x) he)⟩

lemma regular_good {R : Type} [Ring R] (h : Nat.card R = n) [IsLocalRing R]
    (hc : ∃ a b : R, a * b ≠ b * a) : Good (regularData R h) := by
  let m := regularMap R h
  have hm := regularMap_bijective h
  have hv : Function.Bijective (ev (regularData R h)) :=
    (Function.Bijective.of_comp_iff _ hm).mp (by
      have hid : ev (regularData R h) ∘ regularMap R h = id := funext (regular_eval h)
      rw [hid]
      exact Function.bijective_id)
  refine ⟨hv, (noncomm_iff _).mp ?_, ?_⟩
  · obtain ⟨a, b, hab⟩ := hc
    exact ⟨m a, m b, fun he => hab (hm.injective (by simpa only [map_mul] using he))⟩
  · intro f
    obtain ⟨a, rfl⟩ := hm.surjective f
    have hu := IsLocalRing.isUnit_or_isUnit_of_add_one (add_sub_cancel a (1 : R))
    rcases hu with hu | hu
    · exact Or.inl ((unit_iff_action hv _).mp (hu.map m))
    · have hu' : IsUnit (1 - m a) := by simpa only [map_sub, map_one] using hu.map m
      exact Or.inr ((unit_iff_action hv _).mp hu')

lemma target_iff (R : Type) [Ring R] :
    Target n R ↔ ∃ d : Data n, Good d ∧ Nonempty (R ≃+* C d) := by
  constructor
  · rintro ⟨hs, hl, hc⟩
    letI : IsLocalRing R := hl
    exact ⟨regularData R hs, regular_good hs hc,
      ⟨RingEquiv.ofBijective (regularMap R hs) (regularMap_bijective hs)⟩⟩
  · rintro ⟨d, ⟨hv, hc, hu⟩, ⟨e⟩⟩
    obtain ⟨f, g, hfg⟩ := (noncomm_iff d).mpr hc
    have hne : e.symm f * e.symm g ≠ e.symm g * e.symm f := by
      intro hab
      apply hfg
      apply e.symm.injective
      simpa only [map_mul] using hab
    letI : Nontrivial R := ⟨⟨_, _, hne⟩⟩
    refine ⟨(Nat.card_congr (e.toEquiv.trans (Equiv.ofBijective _ hv))).trans d.size,
      IsLocalRing.of_isUnit_or_isUnit_one_sub_self ?_, ⟨_, _, hne⟩⟩
    intro a
    rcases hu (e a) with ha | ha
    · exact Or.inl (by simpa using ((unit_iff_action hv _).mpr ha).map e.symm.toRingHom)
    · exact Or.inr (by
        simpa using ((unit_iff_action hv (1 - e a)).mpr ha).map e.symm.toRingHom)

lemma conjugate_iff (d e : Data n) (hd : Good d) (he : Good e) :
    Nonempty (C d ≃+* C e) ↔ Conjugate d e := by
  let v := AddEquiv.ofBijective (ev d) hd.1
  let w := AddEquiv.ofBijective (ev e) he.1
  constructor
  · rintro ⟨m⟩
    refine ⟨v.symm.trans (m.toAddEquiv.trans w), ?_, ?_⟩
    · change w (m (v.symm (v 1))) = w 1
      rw [v.symm_apply_apply, map_one]
    · intro f
      refine ⟨m f, ?_⟩
      intro x
      obtain ⟨a, rfl⟩ := v.surjective x
      change w (m (v.symm (v (f * a)))) = w (m f * m (v.symm (v a)))
      rw [v.symm_apply_apply, v.symm_apply_apply, map_mul]
  · rintro ⟨u, hu, hc⟩
    let m := v.trans (u.trans w.symm)
    have hm (f : C d) (x : d.A) : u (f.val x) = (m f).val (u x) := by
      obtain ⟨g, hg⟩ := hc f
      have hmg : m f = g := w.injective (by
        change w (w.symm (u (v f))) = w g
        rw [w.apply_symm_apply]
        change u (f.val d.point) = g.val e.point
        rw [← hu]
        exact hg d.point)
      rw [hmg]
      exact hg x
    refine ⟨{ m with map_mul' := ?_ }⟩
    intro f g
    apply w.injective
    change w (w.symm (u (v (f * g)))) = (m f).val ((m g).val e.point)
    rw [w.apply_symm_apply]
    change u (f.val (g.val d.point)) = _
    rw [hm f, hm g, hu]

end OMA.P_mo_141670

theorem OMA.solution : type_of% @OMA.S_mo_141670.main := by
  intro n _
  exact ⟨OMA.P_mo_141670.target_iff, OMA.P_mo_141670.conjugate_iff⟩
