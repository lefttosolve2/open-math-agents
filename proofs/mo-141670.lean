import OMAStatements.S_mo_141670
import Mathlib

/-!
Forward: for a ring `R`, take `A = R`, the point `1` and the right multiplications as
operators. Their commutant is the ring of left multiplications, isomorphic to `R`, and
evaluation at `1` is the inverse isomorphism. Locality gives that `r` or `1 - r` is a unit.
Backward: a bijective element of the commutant has its inverse in the commutant, so the
commutant is local; noncommutativity and cardinality transfer along the isomorphism.
Second part: an isomorphism of commutants gives the additive map `ev ∘ φ ∘ ev⁻¹`, and a
conjugation `u` gives the injective ring map `f ↦ u f u⁻¹`, bijective by counting.
-/

open OMA.S_mo_141670 in
theorem OMA.solution : type_of% @OMA.S_mo_141670.main := by
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hcomm : ∀ (d : Data n) (f : C d), ∀ o ∈ d.ops, ∀ y, o (f.val y) = f.val (o y) :=
    fun d f o ho y => DFunLike.congr_fun ((Subring.mem_centralizer_iff.1 f.2) o ho) y
  have hunit : ∀ (d : Data n) (f : C d), Function.Bijective f.val → IsUnit f := by
    intro d f hf
    let E := AddEquiv.ofBijective f.val hf
    let g : AddMonoid.End d.A := E.symm.toAddMonoidHom
    have hfg : ∀ x, f.val (g x) = x := E.apply_symm_apply
    have hgf : ∀ x, g (f.val x) = x := E.symm_apply_apply
    have hgmem : g ∈ Subring.centralizer d.ops := by
      rw [Subring.mem_centralizer_iff]
      intro o ho
      refine AddMonoidHom.ext fun x => hf.1 ?_
      show f.val (o (g x)) = f.val (g (o x))
      rw [← hcomm d f o ho, hfg, hfg]
    exact ⟨⟨f, ⟨g, hgmem⟩, Subtype.ext (AddMonoidHom.ext hfg),
      Subtype.ext (AddMonoidHom.ext hgf)⟩, rfl⟩
  have hcard : ∀ d : Data n, Good d → Nat.card (C d) = n := fun d hd =>
    (Nat.card_eq_of_bijective (ev d) hd.1).trans d.size
  refine ⟨fun R _ => ⟨?_, ?_⟩, fun d e hd he => ⟨?_, ?_⟩⟩
  · rintro ⟨hR, hloc, a, b, hab⟩
    let d : Data n :=
      { A := R
        size := hR
        point := 1
        ops := Set.range (fun r : R => AddMonoidHom.mulRight r) }
    have hmem : ∀ r : R, (AddMonoidHom.mulLeft r : AddMonoid.End d.A) ∈ Subring.centralizer d.ops := by
      intro r
      refine (Subring.mem_centralizer_iff (R := AddMonoid.End d.A)).2 ?_
      rintro _ ⟨s, rfl⟩
      exact AddMonoidHom.ext fun x => mul_assoc r x s
    have hrep : ∀ (f : C d) (x : R), f.val x = f.val 1 * x := by
      intro f x
      have h := hcomm d f (AddMonoidHom.mulRight x) ⟨x, rfl⟩ 1
      change f.val 1 * x = f.val (1 * x) at h
      rw [h, one_mul]
    let φ : R ≃+* C d :=
      { toFun := fun r => ⟨AddMonoidHom.mulLeft r, hmem r⟩
        invFun := fun f => f.val 1
        left_inv := fun r => mul_one r
        right_inv := fun f => Subtype.ext (AddMonoidHom.ext fun x => (hrep f x).symm)
        map_mul' := fun r s => Subtype.ext (AddMonoidHom.ext fun x => mul_assoc r s x)
        map_add' := fun r s => Subtype.ext (AddMonoidHom.ext fun x => add_mul r s x) }
    have hbij : ∀ u : R, IsUnit u → Function.Bijective (fun x : R => u * x) := by
      intro u hu
      refine ⟨fun x y h => hu.mul_left_cancel h, fun y => ⟨↑hu.unit⁻¹ * y, ?_⟩⟩
      show u * (↑hu.unit⁻¹ * y) = y
      rw [← mul_assoc, hu.mul_val_inv, one_mul]
    refine ⟨d, ⟨φ.symm.bijective, ⟨φ a, φ b, 1, ?_⟩, ?_⟩, ⟨φ⟩⟩
    · change a * (b * 1) ≠ b * (a * 1)
      rw [mul_one, mul_one]
      exact hab
    · intro f
      rcases IsLocalRing.isUnit_or_isUnit_of_add_one (R := R) (a := f.val 1) (b := 1 - f.val 1)
        (by abel) with h | h
      · left
        convert hbij _ h using 1
        exact funext (hrep f)
      · right
        convert hbij _ h using 1
        funext x
        show x - f.val x = (1 - f.val 1) * x
        rw [hrep f x, sub_mul, one_mul]
  · rintro ⟨d, ⟨hev, ⟨f, g, x, hfg⟩, hloc⟩, ⟨e⟩⟩
    have hne : f * g ≠ g * f := fun h => hfg (congrArg (fun k : C d => k.val x) h)
    have hR : e.symm f * e.symm g ≠ e.symm g * e.symm f := by
      intro h
      apply hne
      have := congrArg e h
      rwa [map_mul, map_mul, e.apply_symm_apply, e.apply_symm_apply] at this
    have : Nontrivial R := ⟨⟨_, _, hR⟩⟩
    refine ⟨(Nat.card_congr e.toEquiv).trans (hcard d ⟨hev, ⟨f, g, x, hfg⟩, hloc⟩),
      IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_, _, _, hR⟩
    rcases hloc (e a) with h | h
    · left
      have := (hunit d (e a) h).map e.symm
      rwa [e.symm_apply_apply] at this
    · right
      have := (hunit d (1 - e a) h).map e.symm
      rwa [map_sub, map_one, e.symm_apply_apply] at this
  · rintro ⟨φ⟩
    let ed := AddEquiv.ofBijective (ev d) hd.1
    let ee := AddEquiv.ofBijective (ev e) he.1
    refine ⟨ed.symm.trans (φ.toAddEquiv.trans ee), ?_, fun f => ⟨φ f, fun x => ?_⟩⟩
    · show ee (φ (ed.symm d.point)) = e.point
      rw [show ed.symm d.point = 1 from ed.symm_apply_eq.2 rfl, map_one]
      rfl
    · have h1 : ed.symm (f.val x) = f * ed.symm x := by
        rw [AddEquiv.symm_apply_eq]
        change f.val x = f.val (ed (ed.symm x))
        rw [ed.apply_symm_apply]
      show ee (φ (ed.symm (f.val x))) = (φ f).val (ee (φ (ed.symm x)))
      rw [h1, map_mul]
      rfl
  · rintro ⟨u, -, hconj⟩
    choose G hG using hconj
    have hGval : ∀ f y, (G f).val y = u (f.val (u.symm y)) := by
      intro f y
      rw [hG f (u.symm y), u.apply_symm_apply]
    let Φ : C d →+* C e :=
      { toFun := G
        map_one' := Subtype.ext (AddMonoidHom.ext fun y => by
          show (G 1).val y = y
          rw [hGval]
          exact u.apply_symm_apply y)
        map_mul' := fun f g => Subtype.ext (AddMonoidHom.ext fun y => by
          show (G (f * g)).val y = (G f).val ((G g).val y)
          rw [hGval, hGval, hGval, u.symm_apply_apply]
          rfl)
        map_zero' := Subtype.ext (AddMonoidHom.ext fun y => by
          show (G 0).val y = 0
          rw [hGval]
          exact map_zero u)
        map_add' := fun f g => Subtype.ext (AddMonoidHom.ext fun y => by
          show (G (f + g)).val y = (G f).val y + (G g).val y
          rw [hGval, hGval, hGval]
          exact map_add u _ _) }
    have hinj : Function.Injective Φ := by
      intro f g h
      refine Subtype.ext (AddMonoidHom.ext fun x => u.injective ?_)
      show u (f.val x) = u (g.val x)
      rw [hG, hG]
      exact congrArg (fun k : C e => k.val (u x)) h
    have : Finite (C d) := Nat.finite_of_card_ne_zero (by rw [hcard d hd]; exact hn0)
    have : Finite (C e) := Nat.finite_of_card_ne_zero (by rw [hcard e he]; exact hn0)
    exact ⟨RingEquiv.ofBijective Φ ((Nat.bijective_iff_injective_and_card Φ).2
      ⟨hinj, (hcard d hd).trans (hcard e he).symm⟩)⟩
