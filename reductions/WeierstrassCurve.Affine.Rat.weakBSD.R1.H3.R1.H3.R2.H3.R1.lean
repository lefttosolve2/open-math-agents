import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R2.H3.R1 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R2.H3
-- Credit: @meat-daemon-404

/-!
# Rank-and-divisibility reduction of the modular L-function Taylor-order step

Reduces `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R2.H3` to two independent
arithmetic components:

1. `H1` (Mordell-Weil + trivial 2-divisible Sha[2]): `E(ℚ)` is finitely generated and
   contains no nontrivial infinitely 2-divisible element in `Sha[2]`.
2. `H2` (Taylor order equals algebraic rank): for any weight-2 cusp form `f ∈ S₂(Γ₀(N))`
   matching `E.LFunction`, the least nonvanishing Taylor derivative of `L(f, s)` at `s = 1`
   occurs at order `a = Module.finrank ℤ E.Point`.

In `main` we prove unconditionally via the structure theorem for finitely generated
`ℤ`-modules that for every finitely generated abelian group `A`, letting
`U := 2 • A ⊔ ⨆ n, A[2^n]`, every element of the finite torsion part lies in `2 • T + T[2^∞]`,
and hence `Nat.card (A ⧸ U) = 2 ^ (Module.finrank ℤ A)`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R1

/-- Mordell-Weil finite generation and triviality of the 2-divisible part of `Sha[2]`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    Module.Finite ℤ E.Point ∧
    ∀ x : E.tateShafarevich, (2 : ℕ) • x = 0 →
      (∀ n : ℕ, ∃ y : E.tateShafarevich, (2 ^ n : ℕ) • y = x) → x = 0

/-- The modular L-function of a matching weight-2 cusp form vanishes to exact order `finrank ℤ E(ℚ)` at `s = 1`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let a := Module.finrank ℤ E.Point
    (∀ j < a, iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) ∧
      iteratedDeriv a (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0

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

lemma finite_mem_two_sup_two_tors {T : Type*} [AddCommGroup T] [Finite T] (t : T) :
    t ∈ (nsmulAddMonoidHom (α := T) 2).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := T) (2 ^ n)).ker := by
  let R (k : ℕ) : AddSubgroup T := (nsmulAddMonoidHom (α := T) (2 ^ k)).range
  have hanti : Antitone (fun k => Nat.card (R k)) := by
    refine antitone_nat_of_succ_le fun k => ?_
    have hsub : R (k + 1) ≤ R k := by
      rintro _ ⟨x, rfl⟩
      exact ⟨(2 : ℕ) • x, by change (2 ^ k : ℕ) • ((2 : ℕ) • x) = (2 ^ (k + 1) : ℕ) • x; rw [← mul_smul, ← pow_succ]⟩
    exact Nat.card_le_card_of_injective (AddSubgroup.inclusion hsub) (AddSubgroup.inclusion_injective hsub)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, Nat.card (R (k + 1)) = Nat.card (R k) := by
    by_contra hall
    push Not at hall
    have hlt : ∀ k : ℕ, Nat.card (R (k + 1)) < Nat.card (R k) := fun k =>
      lt_of_le_of_ne (hanti (Nat.le_succ k)) (hall k)
    have hdec : ∀ k : ℕ, Nat.card (R k) + k ≤ Nat.card (R 0) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => have := hlt k; omega
    have := hdec (Nat.card (R 0) + 1)
    omega
  have hsub : R (k + 1) ≤ R k := by
    rintro _ ⟨x, rfl⟩
    exact ⟨(2 : ℕ) • x, by change (2 ^ k : ℕ) • ((2 : ℕ) • x) = (2 ^ (k + 1) : ℕ) • x; rw [← mul_smul, ← pow_succ]⟩
  have hsurj : Function.Surjective (AddSubgroup.inclusion hsub) := by
    let : Fintype (R (k + 1)) := Fintype.ofFinite _
    let : Fintype (R k) := Fintype.ofFinite _
    have hcard : Fintype.card (R (k + 1)) = Fintype.card (R k) := by
      simpa only [Nat.card_eq_fintype_card] using hk
    exact ((Fintype.bijective_iff_injective_and_card (AddSubgroup.inclusion hsub)).mpr
      ⟨AddSubgroup.inclusion_injective hsub, hcard⟩).2
  obtain ⟨⟨_, ⟨s, rfl⟩⟩, hs⟩ := hsurj ⟨(2 ^ k : ℕ) • t, ⟨t, rfl⟩⟩
  have hst : (2 ^ (k + 1) : ℕ) • s = (2 ^ k : ℕ) • t := congrArg Subtype.val hs
  have hdecomp : t = (2 : ℕ) • s + (t - (2 : ℕ) • s) := by abel
  rw [hdecomp]
  refine AddSubgroup.add_mem_sup ⟨s, rfl⟩ ?_
  refine AddSubgroup.mem_iSup_of_mem k ?_
  change (2 ^ k : ℕ) • (t - (2 : ℕ) • s) = 0
  rw [smul_sub, ← mul_smul, ← pow_succ, hst, sub_self]

lemma card_quot_two_sup_tors {A : Type*} [AddCommGroup A] [Module.Finite ℤ A] :
    Nat.card (A ⧸ ((nsmulAddMonoidHom (α := A) 2).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := A) (2 ^ n)).ker)) = 2 ^ (Module.finrank ℤ A) := by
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
  let φ : A →+ (Fin r → ZMod 2) :=
    { toFun := fun a i => ((eqv' a).1 i : ZMod 2)
      map_zero' := by ext i; simp
      map_add' := fun a b => by ext i; simp }
  have hsurj : Function.Surjective φ := by
    intro w
    refine ⟨eqv'.symm (fun i => (w i).val, 0), ?_⟩
    ext i
    simp [φ]
  let U : AddSubgroup A := (nsmulAddMonoidHom (α := A) 2).range ⊔
    ⨆ n : ℕ, (nsmulAddMonoidHom (α := A) (2 ^ n)).ker
  have hker : φ.ker = U := by
    apply le_antisymm
    · intro a ha
      have hdiv : ∀ i, (2 : ℤ) ∣ (eqv' a).1 i := fun i => by
        have hi : ((eqv' a).1 i : ZMod 2) = 0 := congrFun ha i
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd ((eqv' a).1 i) 2).mp hi
      choose u hu using hdiv
      have ht_mem := finite_mem_two_sup_two_tors (eqv' a).2
      rw [AddSubgroup.mem_sup] at ht_mem
      obtain ⟨t₁, ⟨s, hs⟩, t₂, ht₂, htsum⟩ := ht_mem
      have h1 : eqv'.symm (2 • u, t₁) ∈ (nsmulAddMonoidHom (α := A) 2).range := by
        refine ⟨eqv'.symm (u, s), ?_⟩
        apply eqv'.injective
        change eqv' ((2 : ℕ) • eqv'.symm (u, s)) = eqv' (eqv'.symm (2 • u, t₁))
        rw [map_nsmul, eqv'.apply_symm_apply, eqv'.apply_symm_apply]
        exact Prod.ext rfl hs
      have h2 : eqv'.symm (0, t₂) ∈ ⨆ n : ℕ, (nsmulAddMonoidHom (α := A) (2 ^ n)).ker := by
        have hmem_map : t₂ ∈ ⨆ n : ℕ, (nsmulAddMonoidHom (α := T) (2 ^ n)).ker := ht₂
        have hle_sup : (⨆ n : ℕ, (nsmulAddMonoidHom (α := T) (2 ^ n)).ker) ≤
            (⨆ n : ℕ, (nsmulAddMonoidHom (α := A) (2 ^ n)).ker).comap
              (AddMonoidHom.comp eqv'.symm.toAddMonoidHom (AddMonoidHom.inr (Fin r → ℤ) T)) := by
          refine iSup_le fun n => ?_
          intro x hx
          change eqv'.symm (0, x) ∈ ⨆ m : ℕ, (nsmulAddMonoidHom (α := A) (2 ^ m)).ker
          refine AddSubgroup.mem_iSup_of_mem n ?_
          change (2 ^ n : ℕ) • eqv'.symm (0, x) = 0
          apply eqv'.injective
          rw [map_nsmul, eqv'.apply_symm_apply, map_zero]
          exact Prod.ext (by simp) hx
        exact hle_sup hmem_map
      have ha_eq : a = eqv'.symm (2 • u, t₁) + eqv'.symm (0, t₂) := by
        apply eqv'.injective
        rw [map_add, eqv'.apply_symm_apply, eqv'.apply_symm_apply]
        apply Prod.ext
        · ext i
          have := hu i
          simp only [Prod.fst_add, Pi.add_apply, Pi.zero_apply, add_zero, two_smul]
          linarith
        · simpa using htsum.symm
      rw [ha_eq]
      exact AddSubgroup.add_mem_sup h1 h2
    · refine sup_le ?_ (iSup_le fun n => ?_)
      · rintro _ ⟨b, rfl⟩
        ext i
        show (((eqv' ((2 : ℕ) • b)).1 i : ℤ) : ZMod 2) = 0
        have h := map_nsmul eqv'.toAddEquiv 2 b
        have hi : (eqv' ((2 : ℕ) • b)).1 i = (2 : ℕ) • (eqv' b).1 i :=
          congrFun (Prod.ext_iff.mp h).1 i
        rw [hi, two_smul, Int.cast_add, ← two_mul]
        have h2 : (2 : ZMod 2) = 0 := rfl
        rw [h2, zero_mul]
      · intro a ha
        ext i
        show ((eqv' a).1 i : ZMod 2) = 0
        have ha' : (2 ^ n : ℕ) • a = 0 := ha
        have h := map_nsmul eqv'.toAddEquiv (2 ^ n) a
        rw [ha', map_zero] at h
        have hi : (2 ^ n : ℕ) • (eqv' a).1 i = 0 := congrFun (Prod.ext_iff.mp h.symm).1 i
        have hpow : (2 ^ n : ℤ) ≠ 0 := pow_ne_zero n (by decide)
        have hz : (eqv' a).1 i = 0 := by
          have : (2 ^ n : ℤ) * (eqv' a).1 i = 0 := by simpa [zsmul_eq_mul] using hi
          exact (mul_eq_zero.mp this).resolve_left hpow
        simp [hz]
  have heq : (A ⧸ U) ≃ (Fin r → ZMod 2) :=
    (QuotientAddGroup.quotientAddEquivOfEq hker.symm).toEquiv.trans
      (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    hfinrank]

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2.H3 := by
  intro h1 h2 E hE N hN f hf
  obtain ⟨hMW, hdiv⟩ := @h1 E hE
  obtain ⟨hvan, hne⟩ := @h2 E hE N hN f hf
  refine ⟨Module.finrank ℤ E.Point, hvan, hne, ?_⟩
  have hU : Nat.card (E.Point ⧸ ((nsmulAddMonoidHom (α := E.Point) 2).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := E.Point) (2 ^ n)).ker)) =
      2 ^ Module.finrank ℤ E.Point := card_quot_two_sup_tors (A := E.Point)
  let V : AddSubgroup E.tateShafarevich := (nsmulAddMonoidHom (α := E.tateShafarevich) 2).ker ⊓
    ⨅ n : ℕ, (nsmulAddMonoidHom (α := E.tateShafarevich) (2 ^ n)).range
  have hV : Nat.card V = 1 := by
    have hsub : Subsingleton V := ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => by
      have ha0 : a = 0 := hdiv a ha.1 fun n => AddSubgroup.mem_iInf.mp ha.2 n
      have hb0 : b = 0 := hdiv b hb.1 fun n => AddSubgroup.mem_iInf.mp hb.2 n
      exact Subtype.ext (ha0.trans hb0.symm)⟩
    have : Nonempty V := ⟨⟨0, V.zero_mem⟩⟩
    exact Nat.card_unique
  rw [hU, hV, mul_one]

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R1
