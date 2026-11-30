import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4.H2.R1 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4.H2
-- Credit: @meat-daemon-404

/-!
# Arithmetic-analytic separation of the dyadic layer growth step (`R1.H3.R1.H3.R4.H2`)

Reduces `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4.H2` to two independent components:

1. `H1` (Eventual dyadic growth at algebraic rank): `E(ℚ)` is finitely generated, `Sha[2]` is
   finite, and `Sha[2^n]` eventually stabilizes in size (no nontrivial 2-divisible elements).
2. `H2` (Analytic rank equals algebraic rank): if `a` is the least nonvanishing Taylor order
   of `ModularForm.L two_pos f` at `s = 1` for a coefficient-matched weight-2 cusp form `f`,
   then `a = Module.finrank ℤ E.Point`.

In `main` we prove unconditionally via the structure theorem for finitely generated `ℤ`-modules
that `|A / 2^(n+1) A| = 2^(finrank ℤ A) * |A / 2^n A|` for all large `n` (once `2^n` kills the
finite 2-primary torsion), and combined with stabilization of `|Sha[2^n]|` this yields
`D (n + 1) * s (n + 1) = 2 ^ a * (D n * s n)` with `D n * s n ≠ 0` for all large `n`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1

/-- Mordell-Weil finite generation and eventual stabilization of the nonzero `Sha[2^n]` counts. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    Module.Finite ℤ E.Point ∧
    let s : ℕ → ℕ := fun n ↦ Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → s n ≠ 0 ∧ s (n + 1) = s n

/-- The first nonvanishing Taylor order of `L(f, s)` at `s = 1` equals `Module.finrank ℤ E.Point`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) (a : ℕ),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    (∀ j : ℕ, j < a → iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
    iteratedDeriv a (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
    a = Module.finrank ℤ E.Point

lemma finite_int_quot_span {p : ℤ} (hp : p ≠ 0) :
    Finite (ℤ ⧸ (Ideal.span ({p} : Set ℤ) : Submodule ℤ ℤ)) := by
  let φ : ℤ →+ ZMod p.natAbs := (Int.castRingHom (ZMod p.natAbs)).toAddMonoidHom
  have hne : NeZero p.natAbs := ⟨Int.natAbs_ne_zero.mpr hp⟩
  have hker : φ.ker = (Ideal.span ({p} : Set ℤ) : Submodule ℤ ℤ).toAddSubgroup := by
    ext x
    simp only [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, Ideal.mem_span_singleton, φ,
      RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, eq_intCast,
      ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_natAbs, abs_dvd]
  have hinj : Function.Injective (QuotientAddGroup.lift _ φ (fun x hx => by
      have : x ∈ φ.ker := hker.symm ▸ hx
      exact this)) := by
    intro a b hab
    refine QuotientAddGroup.induction_on a (fun x => QuotientAddGroup.induction_on b (fun y => ?_)) hab
    intro hxy
    simp only [QuotientAddGroup.lift_mk] at hxy
    rw [QuotientAddGroup.eq]
    have hmem : -x + y ∈ φ.ker := by
      rw [AddMonoidHom.mem_ker, map_add, map_neg, hxy, neg_add_cancel]
    exact hker ▸ hmem
  exact Finite.of_injective _ hinj

lemma card_quot_two_pow_fin_int (r n : ℕ) :
    Nat.card ((Fin r → ℤ) ⧸ (nsmulAddMonoidHom (α := Fin r → ℤ) (2 ^ n)).range) = (2 ^ n) ^ r := by
  let m : ℕ := 2 ^ n
  have hm : NeZero m := ⟨pow_ne_zero n (by decide)⟩
  let φ : (Fin r → ℤ) →+ (Fin r → ZMod m) :=
    { toFun := fun v i => (v i : ZMod m)
      map_zero' := by ext i; simp
      map_add' := fun u v => by ext i; simp }
  have hsurj : Function.Surjective φ := by
    intro w
    refine ⟨fun i => (w i).val, ?_⟩
    ext i
    simp [φ]
  have hker : φ.ker = (nsmulAddMonoidHom (α := Fin r → ℤ) m).range := by
    ext v
    simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range, nsmulAddMonoidHom_apply]
    constructor
    · intro hv
      have hdiv : ∀ i, (m : ℤ) ∣ v i := fun i => by
        have hi : (v i : ZMod m) = 0 := congrFun hv i
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd (v i) m).mp hi
      choose u hu using hdiv
      refine ⟨u, ?_⟩
      ext i
      have := hu i
      simpa [nsmul_eq_mul] using this.symm
    · rintro ⟨u, rfl⟩
      ext i
      show (((m : ℕ) • u i : ℤ) : ZMod m) = 0
      rw [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
  have heq : ((Fin r → ℤ) ⧸ (nsmulAddMonoidHom (α := Fin r → ℤ) m).range) ≃ (Fin r → ZMod m) :=
    (QuotientAddGroup.quotientAddEquivOfEq hker.symm).toEquiv.trans
      (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]

lemma eventual_dyadic_quot_growth {A : Type*} [AddCommGroup A] [Module.Finite ℤ A] :
    let D : ℕ → ℕ := fun n ↦ Nat.card (A ⧸ (nsmulAddMonoidHom (α := A) (2 ^ n)).range)
    ∃ M : ℕ, ∀ n : ℕ, M ≤ n → D n ≠ 0 ∧ D (n + 1) = 2 ^ (Module.finrank ℤ A) * D n := by
  classical
  obtain ⟨r, ι, hι, p, hp, e, ⟨eqv⟩⟩ := Module.equiv_free_prod_directSum (R := ℤ) (M := A)
  let T := DirectSum ι (fun i => ℤ ⧸ (Ideal.span ({p i ^ e i} : Set ℤ) : Submodule ℤ ℤ))
  have hT_fin : Finite T := by
    have hcomp : ∀ i : ι, Finite (ℤ ⧸ (Ideal.span ({p i ^ e i} : Set ℤ) : Submodule ℤ ℤ)) :=
      fun i => finite_int_quot_span (pow_ne_zero (e i) (hp i).ne_zero)
    exact Finite.of_equiv (∀ i : ι, ℤ ⧸ (Ideal.span ({p i ^ e i} : Set ℤ) : Submodule ℤ ℤ))
      (DFinsupp.equivFunOnFintype).symm
  let eqv' : A ≃ₗ[ℤ] (Fin r → ℤ) × T :=
    eqv.trans ((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin r)).prodCongr (LinearEquiv.refl ℤ T))
  have hfinrank : Module.finrank ℤ A = r := by
    rw [eqv'.finrank_eq]
    have hfin_prod : Module.Finite ℤ ((Fin r → ℤ) × T) := Module.Finite.equiv eqv'
    have hge : r ≤ Module.finrank ℤ ((Fin r → ℤ) × T) := by
      let b : Fin r → (Fin r → ℤ) × T := fun i => (Pi.single i 1, 0)
      have hb : LinearIndependent ℤ b := by
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        have h1 : (∑ j : Fin r, g j • (Pi.single j (1 : ℤ) : Fin r → ℤ)) i = 0 := by
          have := congrArg Prod.fst hg
          simp only [b, Prod.smul_fst, Prod.fst_sum, Prod.fst_zero] at this
          exact congrFun this i
        simpa [Finset.sum_apply, Pi.single_apply] using h1
      simpa [Fintype.card_fin] using hb.fintype_card_le_finrank
    have hle : Module.finrank ℤ ((Fin r → ℤ) × T) ≤ r := by
      have hcard_le : Module.rank ℤ ((Fin r → ℤ) × T) ≤ (r : Cardinal) := by
        rw [Module.rank_def]
        refine ciSup_le fun ⟨s, hs⟩ => ?_
        have hs' : LinearIndependent ℤ (fun x : s => (x.1).1) := by
          have hs_ind : LinearIndependent ℤ (fun x : s => x.1) := hs
          rw [linearIndependent_iff'] at hs_ind ⊢
          intro t g hg i hi
          let z : (Fin r → ℤ) × T := ∑ j ∈ t, g j • j.1
          have hz1 : z.1 = 0 := by simpa [z, Prod.fst_sum, Prod.smul_fst] using hg
          have hord : 0 < addOrderOf z.2 := (isOfFinAddOrder_of_finite z.2).addOrderOf_pos
          have hz0 : (addOrderOf z.2 : ℤ) • z = 0 := by
            apply Prod.ext
            · simp [hz1]
            · change (addOrderOf z.2 : ℤ) • z.2 = 0
              rw [natCast_zsmul, addOrderOf_nsmul_eq_zero]
          have hsum0 : ∑ j ∈ t, ((addOrderOf z.2 : ℤ) * g j) • j.1 = 0 := by
            simpa [z, Finset.smul_sum, mul_smul] using hz0
          have hmul0 := hs_ind t (fun j => (addOrderOf z.2 : ℤ) * g j) hsum0 i hi
          exact (mul_eq_zero.mp hmul0).resolve_left (Int.natCast_ne_zero.mpr hord.ne')
        have hle_rank := hs'.cardinal_lift_le_rank
        have hFr : Module.rank ℤ (Fin r → ℤ) = r := by rw [rank_fun', Fintype.card_fin]
        rw [hFr] at hle_rank
        simpa using hle_rank
      have hnat : Module.finrank ℤ ((Fin r → ℤ) × T) =
          Cardinal.toNat (Module.rank ℤ ((Fin r → ℤ) × T)) := rfl
      rw [hnat]
      exact (Cardinal.toNat_le_toNat hcard_le Cardinal.natCast_lt_aleph0).trans_eq
        (Cardinal.toNat_natCast r)
    exact le_antisymm hle hge
  have hD_prod : ∀ n : ℕ,
      Nat.card (A ⧸ (nsmulAddMonoidHom (α := A) (2 ^ n)).range) =
        (2 ^ n) ^ r * Nat.card (T ⧸ (nsmulAddMonoidHom (α := T) (2 ^ n)).range) := by
    intro n
    let q1 : (Fin r → ℤ) →+ ((Fin r → ℤ) ⧸ (nsmulAddMonoidHom (α := Fin r → ℤ) (2 ^ n)).range) :=
      QuotientAddGroup.mk' _
    let q2 : T →+ (T ⧸ (nsmulAddMonoidHom (α := T) (2 ^ n)).range) :=
      QuotientAddGroup.mk' _
    let ψ : A →+ ((Fin r → ℤ) ⧸ (nsmulAddMonoidHom (α := Fin r → ℤ) (2 ^ n)).range) ×
        (T ⧸ (nsmulAddMonoidHom (α := T) (2 ^ n)).range) :=
      { toFun := fun a => (q1 (eqv' a).1, q2 (eqv' a).2)
        map_zero' := by simp
        map_add' := fun a b => by simp [Prod.mk_add_mk] }
    have hsurj : Function.Surjective ψ := by
      rintro ⟨x, y⟩
      obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ y
      exact ⟨eqv'.symm (u, t), by simp [ψ, q1, q2]⟩
    have hker : ψ.ker = (nsmulAddMonoidHom (α := A) (2 ^ n)).range := by
      ext a
      simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range, nsmulAddMonoidHom_apply, ψ,
        AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk_eq_zero, q1, q2,
        QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
      constructor
      · rintro ⟨⟨u, hu⟩, ⟨t, ht⟩⟩
        refine ⟨eqv'.symm (u, t), ?_⟩
        apply eqv'.injective
        rw [map_nsmul, eqv'.apply_symm_apply]
        exact Prod.ext hu ht
      · rintro ⟨b, rfl⟩
        have h := map_nsmul eqv'.toAddEquiv (2 ^ n) b
        exact ⟨⟨(eqv' b).1, (Prod.ext_iff.mp h).1.symm⟩, ⟨(eqv' b).2, (Prod.ext_iff.mp h).2.symm⟩⟩
    have heq := (QuotientAddGroup.quotientAddEquivOfEq hker.symm).toEquiv.trans
      (QuotientAddGroup.quotientKerEquivOfSurjective ψ hsurj).toEquiv
    rw [Nat.card_congr heq, Nat.card_prod, card_quot_two_pow_fin_int]
  let qT (n : ℕ) : ℕ := Nat.card (T ⧸ (nsmulAddMonoidHom (α := T) (2 ^ n)).range)
  have hqT_mono : Monotone qT := by
    refine monotone_nat_of_le_succ fun n => ?_
    have hsub : (nsmulAddMonoidHom (α := T) (2 ^ (n + 1))).range ≤
        (nsmulAddMonoidHom (α := T) (2 ^ n)).range := by
      rintro _ ⟨x, rfl⟩
      exact ⟨(2 : ℕ) • x, by change (2 ^ n : ℕ) • ((2 : ℕ) • x) = (2 ^ (n + 1) : ℕ) • x; rw [← mul_smul, ← pow_succ]⟩
    have hsurj : Function.Surjective (QuotientAddGroup.map _ _ (AddMonoidHom.id T) (by simpa using hsub)) :=
      fun y => QuotientAddGroup.induction_on y fun t => ⟨QuotientAddGroup.mk t, rfl⟩
    exact Nat.card_le_card_of_surjective _ hsurj
  have hqT_le : ∀ n, qT n ≤ Nat.card T := fun n =>
    Nat.card_le_card_of_surjective _ (QuotientAddGroup.mk'_surjective _)
  obtain ⟨M, hM⟩ := OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1.eventually_const_of_monotone_of_le
    qT hqT_mono (Nat.card T) hqT_le
  refine ⟨M, fun n hn => ?_⟩
  have hq_pos : 0 < qT n := by
    have : Nonempty (T ⧸ (nsmulAddMonoidHom (α := T) (2 ^ n)).range) := ⟨0⟩
    exact Nat.card_pos
  have hq_eq : qT (n + 1) = qT n := (hM (n + 1) (by omega)).trans (hM n hn).symm
  constructor
  · dsimp only
    rw [hD_prod n]
    exact mul_ne_zero (pow_ne_zero r (pow_ne_zero n (by decide))) hq_pos.ne'
  · dsimp only
    rw [hD_prod (n + 1), hD_prod n, hfinrank]
    change (2 ^ (n + 1)) ^ r * qT (n + 1) = 2 ^ r * ((2 ^ n) ^ r * qT n)
    rw [hq_eq, pow_succ', mul_pow, mul_assoc]

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4.H2 := by
  intro h1 h2 E hE N hN f a hc hlow hne
  obtain ⟨hMW, ⟨N_s, hNs⟩⟩ := @h1 E hE
  have ha : a = Module.finrank ℤ E.Point := @h2 E hE N hN f a hc hlow hne
  obtain ⟨M_D, hMD⟩ := eventual_dyadic_quot_growth (A := E.Point)
  refine ⟨max M_D N_s, fun n hn => ?_⟩
  have hD := hMD n (le_trans (le_max_left _ _) hn)
  have hs := hNs n (le_trans (le_max_right _ _) hn)
  refine ⟨mul_ne_zero hD.1 hs.1, ?_⟩
  rw [hD.2, hs.2, ha, mul_assoc]

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1
