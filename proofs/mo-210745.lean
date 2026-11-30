-- Adapted from lefttosolve2/open-math-agents#73703 (Apache-2.0); modified.
import OMAStatements.S_mo_210745

/-!
# Proof of existence of isotropic `r`-spreads in finite symplectic spaces (MO 210745)

Given a finite field `F` of characteristic `p` and `r ∣ n` (`n = r * d`, `r, d > 0`), we form
the tower of finite field extensions `F ⊆ L ⊆ K` with `[L : F] = r` and `[K : L] = d` using
`FiniteField.Extension`. On `K × K`, the form `ω₀((x₁, y₁), (x₂, y₂)) = Tr_{K/F}(x₁ y₂ - y₁ x₂)`
is a nondegenerate alternating `F`-bilinear form of dimension `2n`, and the `1`-dimensional
`L`-lines `{(c * x, c * y) | c ∈ L}` form an isotropic `r`-spread of `(K × K, ω₀)`.
Finally, we prove by induction on `n` that any two `2n`-dimensional nondegenerate alternating
bilinear spaces over a field are isometric (via a Darboux basis), and transport the spread to `V`.
-/

namespace OMA.P_mo_210745

section Darboux

/-- Standard symplectic form on `(Fin n → F) × (Fin n → F)`. -/
private def stdSymp (F : Type*) [Field F] (n : ℕ) :
    LinearMap.BilinForm F ((Fin n → F) × (Fin n → F)) :=
  LinearMap.mk₂ F
    (fun u v => ∑ i : Fin n, (u.1 i * v.2 i - u.2 i * v.1 i))
    (fun u₁ u₂ v => by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring)
    (fun c u v => by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring)
    (fun u v₁ v₂ => by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring)
    (fun c u v => by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring)

/-- Every `2n`-dimensional nondegenerate alternating bilinear space over a field is isometric
to the standard symplectic space `(Fin n → F) × (Fin n → F)`. -/
private lemma exists_isometry_stdSymp {F : Type*} [Field F] :
    ∀ (n : ℕ) (V : Type*) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
      (ω : LinearMap.BilinForm F V),
      ω.IsAlt → ω.Nondegenerate → Module.finrank F V = 2 * n →
      Nonempty { e : V ≃ₗ[F] ((Fin n → F) × (Fin n → F)) //
        ∀ u v, stdSymp F n (e u) (e v) = ω u v } := by
  intro n
  induction n with
  | zero =>
    intro V _ _ _ ω _ _ hdim
    have hsubV : Subsingleton V := Module.finrank_zero_iff.mp (by simpa using hdim)
    refine ⟨⟨{
      toFun := fun _ => (0, 0)
      map_add' := fun _ _ => by simp
      map_smul' := fun _ _ => by simp
      invFun := fun _ => 0
      left_inv := fun x => Subsingleton.elim _ _
      right_inv := fun y => Subsingleton.elim _ _
    }, fun u v => ?_⟩⟩
    have hu : u = 0 := Subsingleton.elim u 0
    subst hu
    simp [stdSymp]
  | succ m ih =>
    intro V _ _ _ ω halt hnd hdim
    have hVpos : 0 < Module.finrank F V := by omega
    have hVnontriv : Nontrivial V := Module.nontrivial_of_finrank_pos hVpos
    obtain ⟨e0, he0⟩ := exists_ne (0 : V)
    have hne : ∃ f0 : V, ω e0 f0 ≠ 0 := by
      by_contra h
      push Not at h
      exact he0 (hnd.1 e0 h)
    obtain ⟨f0', hf0'⟩ := hne
    let f0 : V := (ω e0 f0')⁻¹ • f0'
    have hef : ω e0 f0 = 1 := by
      simp only [f0, map_smul, smul_eq_mul]
      exact inv_mul_cancel₀ hf0'
    have hfe : ω f0 e0 = -1 := by
      rw [← halt.neg_eq e0 f0, hef]
    have hee : ω e0 e0 = 0 := halt e0
    have hff : ω f0 f0 = 0 := halt f0
    -- Orthogonal complement W = {w : V | ω e0 w = 0 ∧ ω f0 w = 0}
    let W : Submodule F V := LinearMap.ker (ω e0) ⊓ LinearMap.ker (ω f0)
    -- Projection onto W: π(v) = v - (ω e0 v) • f0 + (ω f0 v) • e0
    have hproj_mem : ∀ v : V, v - (ω e0 v) • f0 + (ω f0 v) • e0 ∈ W := by
      intro v
      refine ⟨?_, ?_⟩
      · change ω e0 (v - (ω e0 v) • f0 + (ω f0 v) • e0) = 0
        simp only [map_add, map_sub, map_smul, smul_eq_mul, hef, hee, mul_one, mul_zero]
        ring
      · change ω f0 (v - (ω e0 v) • f0 + (ω f0 v) • e0) = 0
        simp only [map_add, map_sub, map_smul, smul_eq_mul, hfe, hff, mul_neg, mul_one, mul_zero]
        ring
    let H : Submodule F V := Submodule.span F {e0, f0}
    -- Direct sum V = H ⊕ W
    have hdisj : Disjoint H W := by
      rw [Submodule.disjoint_def]
      intro x hxH hxW
      rw [Submodule.mem_span_pair] at hxH
      rcases hxH with ⟨a, b, rfl⟩
      have h1 : ω e0 (a • e0 + b • f0) = 0 := hxW.1
      have h2 : ω f0 (a • e0 + b • f0) = 0 := hxW.2
      simp only [map_add, map_smul, smul_eq_mul, hee, hef, hfe, hff, mul_zero, zero_add,
        mul_one, mul_neg, add_zero] at h1 h2
      have ha : a = 0 := by linear_combination -h2
      simp [ha, h1]
    have hsup : H ⊔ W = ⊤ := by
      rw [eq_top_iff]
      intro v _
      have hv : v = ((ω e0 v) • f0 + (-(ω f0 v)) • e0) +
          (v - (ω e0 v) • f0 + (ω f0 v) • e0) := by
        simp only [neg_smul]
        abel
      rw [hv]
      refine Submodule.add_mem_sup ?_ (hproj_mem v)
      rw [Submodule.mem_span_pair]
      exact ⟨-(ω f0 v), ω e0 v, add_comm _ _⟩
    -- finrank H = 2
    have hlin : LinearIndependent F ![e0, f0] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hg' : g 0 • e0 + g 1 • f0 = 0 := by
        simpa [Fin.sum_univ_two] using hg
      have h1 : ω e0 (g 0 • e0 + g 1 • f0) = 0 := by rw [hg', map_zero]
      have h2 : ω f0 (g 0 • e0 + g 1 • f0) = 0 := by rw [hg', map_zero]
      simp only [map_add, map_smul, smul_eq_mul, hee, hef, hfe, hff, mul_zero, zero_add,
        mul_one, mul_neg, add_zero] at h1 h2
      intro i
      fin_cases i
      · exact neg_eq_zero.mp h2
      · exact h1
    have hdimH : Module.finrank F H = 2 := by
      have hset : ({e0, f0} : Set V) = Set.range ![e0, f0] := by
        ext x; simp [Fin.exists_fin_two]; tauto
      have hspan : H = Submodule.span F (Set.range ![e0, f0]) := by
        change Submodule.span F {e0, f0} = _
        rw [hset]
      rw [hspan, finrank_span_eq_card hlin, Fintype.card_fin]
    have hdimW : Module.finrank F W = 2 * m := by
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq H W
      rw [hsup, finrank_top, hdisj.eq_bot, finrank_bot, add_zero, hdimH, hdim] at hadd
      omega
    -- Restrict ω to W
    let ωW : LinearMap.BilinForm F W := ω.restrict W
    have hW_alt : ωW.IsAlt := fun w => halt w.1
    have hW_nd : ωW.Nondegenerate := by
      have hW_sepL : ωW.SeparatingLeft := by
        intro w hw
        apply Subtype.ext
        apply hnd.1 w.1
        intro v
        have hv : v = (ω e0 v) • f0 - (ω f0 v) • e0 + (v - (ω e0 v) • f0 + (ω f0 v) • e0) := by
          abel
        have hwe0 : ω e0 w.1 = 0 := w.2.1
        have hwf0 : ω f0 w.1 = 0 := w.2.2
        have hwe : ω w.1 e0 = 0 := by rw [← halt.neg_eq e0 w.1, hwe0, neg_zero]
        have hwf : ω w.1 f0 = 0 := by rw [← halt.neg_eq f0 w.1, hwf0, neg_zero]
        have hww : ω w.1 (v - (ω e0 v) • f0 + (ω f0 v) • e0) = 0 :=
          hw ⟨v - (ω e0 v) • f0 + (ω f0 v) • e0, hproj_mem v⟩
        calc ω w.1 v
            = ω w.1 ((ω e0 v) • f0 - (ω f0 v) • e0 + (v - (ω e0 v) • f0 + (ω f0 v) • e0)) := by
                conv_lhs => rw [hv]
          _ = (ω e0 v) • ω w.1 f0 - (ω f0 v) • ω w.1 e0 +
                ω w.1 (v - (ω e0 v) • f0 + (ω f0 v) • e0) := by
                rw [map_add, map_sub, LinearMap.map_smul (ω w.1) (ω e0 v) f0,
                  LinearMap.map_smul (ω w.1) (ω f0 v) e0]
          _ = 0 := by rw [hwf, hwe, hww]; simp
      refine ⟨hW_sepL, fun w hw => hW_sepL w fun u => ?_⟩
      rw [← hW_alt.neg_eq, hw u, neg_zero]
    obtain ⟨⟨eW, heW⟩⟩ := ih W ωW hW_alt hW_nd hdimW
    -- Build V ≃ₗ[F] (Fin (m+1) → F) × (Fin (m+1) → F)
    let π : V →ₗ[F] W := {
      toFun := fun v => ⟨v - (ω e0 v) • f0 + (ω f0 v) • e0, hproj_mem v⟩
      map_add' := fun u v => by
        apply Subtype.ext
        simp only [Submodule.coe_add, map_add, add_smul]
        abel
      map_smul' := fun c v => by
        apply Subtype.ext
        simp only [SetLike.val_smul, map_smul, smul_eq_mul, smul_add, smul_sub, mul_smul,
          RingHom.id_apply]
    }
    let toF : V →ₗ[F] ((Fin (m + 1) → F) × (Fin (m + 1) → F)) := {
      toFun := fun v =>
        (Fin.cons (-(ω f0 v)) (eW (π v)).1, Fin.cons (ω e0 v) (eW (π v)).2)
      map_add' := fun u v => by
        ext i <;> refine Fin.cases ?_ ?_ i <;> simp [map_add]
        ring
      map_smul' := fun c v => by
        ext i <;> refine Fin.cases ?_ ?_ i <;> simp [map_smul]
    }
    let invF : ((Fin (m + 1) → F) × (Fin (m + 1) → F)) → V := fun p =>
      (p.1 0) • e0 + (p.2 0) • f0 + (eW.symm (p.1 ∘ Fin.succ, p.2 ∘ Fin.succ)).1
    have hleft : Function.LeftInverse invF toF := by
      intro v
      have hcomp : ((Fin.cons (-(ω f0 v)) (eW (π v)).1) ∘ Fin.succ,
          (Fin.cons (ω e0 v) (eW (π v)).2) ∘ Fin.succ) = eW (π v) := by
        ext i <;> simp
      simp only [invF, toF, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_zero, hcomp,
        LinearEquiv.symm_apply_apply]
      change -(ω f0 v) • e0 + (ω e0 v) • f0 + (v - (ω e0 v) • f0 + (ω f0 v) • e0) = v
      simp only [neg_smul]
      abel
    have hright : Function.RightInverse invF toF := by
      intro p
      set w : W := eW.symm (p.1 ∘ Fin.succ, p.2 ∘ Fin.succ) with hw_def
      have he0_inv : ω e0 (invF p) = p.2 0 := by
        simp only [invF, map_add, map_smul, smul_eq_mul, hee, hef, mul_zero, zero_add, mul_one]
        have : ω e0 w.1 = 0 := w.2.1
        rw [this, add_zero]
      have hf0_inv : ω f0 (invF p) = -(p.1 0) := by
        simp only [invF, map_add, map_smul, smul_eq_mul, hfe, hff, mul_zero, add_zero, mul_neg, mul_one]
        have : ω f0 w.1 = 0 := w.2.2
        rw [this, add_zero]
      have hπ_inv : π (invF p) = w := by
        apply Subtype.ext
        change invF p - (ω e0 (invF p)) • f0 + (ω f0 (invF p)) • e0 = w.1
        rw [he0_inv, hf0_inv]
        simp only [invF, neg_smul]
        abel
      ext i <;> refine Fin.cases ?_ ?_ i
      · simp [toF, hf0_inv]
      · intro j; simp [toF, hπ_inv, hw_def]
      · simp [toF, he0_inv]
      · intro j; simp [toF, hπ_inv, hw_def]
    refine ⟨⟨LinearEquiv.ofLinear toF
      { toFun := invF
        map_add' := fun p q => by
          apply hleft.injective
          rw [hright (p + q), map_add, hright p, hright q]
        map_smul' := fun c p => by
          apply hleft.injective
          rw [hright (c • p), map_smul, hright p]
          rfl }
      (LinearMap.ext hright) (LinearMap.ext hleft), fun u v => ?_⟩⟩
    change stdSymp F (m + 1) (toF u) (toF v) = ω u v
    simp only [stdSymp, LinearMap.mk₂_apply, toF, LinearMap.coe_mk, AddHom.coe_mk,
      Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have hW_eq : ∑ i : Fin m, ((eW (π u)).1 i * (eW (π v)).2 i - (eW (π u)).2 i * (eW (π v)).1 i) =
        ω (π u).1 (π v).1 := heW (π u) (π v)
    rw [hW_eq]
    have hu_eq : u = (-(ω f0 u)) • e0 + (ω e0 u) • f0 + (π u).1 := by
      change u = (-(ω f0 u)) • e0 + (ω e0 u) • f0 + (u - (ω e0 u) • f0 + (ω f0 u) • e0)
      simp only [neg_smul]; abel
    have hv_eq : v = (-(ω f0 v)) • e0 + (ω e0 v) • f0 + (π v).1 := by
      change v = (-(ω f0 v)) • e0 + (ω e0 v) • f0 + (v - (ω e0 v) • f0 + (ω f0 v) • e0)
      simp only [neg_smul]; abel
    conv_rhs => rw [hu_eq, hv_eq]
    have hue0 : ω e0 (π u).1 = 0 := (π u).2.1
    have huf0 : ω f0 (π u).1 = 0 := (π u).2.2
    have hue : ω (π u).1 e0 = 0 := by rw [← halt.neg_eq e0 (π u).1, hue0, neg_zero]
    have huf : ω (π u).1 f0 = 0 := by rw [← halt.neg_eq f0 (π u).1, huf0, neg_zero]
    have hve : ω e0 (π v).1 = 0 := (π v).2.1
    have hvf : ω f0 (π v).1 = 0 := (π v).2.2
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hee, hef, hfe, hff, hue, huf, hve, hvf]
    ring

end Darboux

section FieldModel

/-- The trace symplectic form on `K × K` over `F`. -/
private noncomputable def traceSymp (F K : Type*) [Field F] [Field K] [Algebra F K] :
    LinearMap.BilinForm F (K × K) :=
  LinearMap.mk₂ F
    (fun u v => Algebra.trace F K (u.1 * v.2 - u.2 * v.1))
    (fun u₁ u₂ v => by
      have : (u₁.1 + u₂.1) * v.2 - (u₁.2 + u₂.2) * v.1 =
          (u₁.1 * v.2 - u₁.2 * v.1) + (u₂.1 * v.2 - u₂.2 * v.1) := by ring
      simp only [Prod.fst_add, Prod.snd_add, this, map_add])
    (fun c u v => by
      have : (c • u.1) * v.2 - (c • u.2) * v.1 = c • (u.1 * v.2 - u.2 * v.1) := by
        simp only [Algebra.smul_def]; ring
      simp only [Prod.smul_fst, Prod.smul_snd, this, map_smul])
    (fun u v₁ v₂ => by
      have : u.1 * (v₁.2 + v₂.2) - u.2 * (v₁.1 + v₂.1) =
          (u.1 * v₁.2 - u.2 * v₁.1) + (u.1 * v₂.2 - u.2 * v₂.1) := by ring
      simp only [Prod.fst_add, Prod.snd_add, this, map_add])
    (fun c u v => by
      have : u.1 * (c • v.2) - u.2 * (c • v.1) = c • (u.1 * v.2 - u.2 * v.1) := by
        simp only [Algebra.smul_def]; ring
      simp only [Prod.smul_fst, Prod.smul_snd, this, map_smul])

private lemma traceSymp_isAlt (F K : Type*) [Field F] [Field K] [Algebra F K] :
    (traceSymp F K).IsAlt := by
  intro u
  simp only [traceSymp, LinearMap.mk₂_apply]
  rw [mul_comm u.2 u.1, sub_self, map_zero]

private lemma traceSymp_nondegenerate (F K : Type*) [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] [Algebra.IsSeparable F K] :
    (traceSymp F K).Nondegenerate := by
  have hL : (traceSymp F K).SeparatingLeft := by
    intro u hu
    have htr := traceForm_nondegenerate F K
    ext
    · apply htr.1 u.1
      intro y
      have h := hu (0, y)
      simpa [traceSymp, Algebra.traceForm_apply] using h
    · apply htr.1 u.2
      intro x
      have h := hu (x, 0)
      simp only [traceSymp, LinearMap.mk₂_apply, mul_zero, zero_sub, map_neg, neg_eq_zero] at h
      simpa [Algebra.traceForm_apply] using h
  refine ⟨hL, fun u hu => hL u fun v => ?_⟩
  rw [← (traceSymp_isAlt F K).neg_eq, hu v, neg_zero]

end FieldModel

theorem proof_main :
    ∀ (F : Type) [Field F] [Fintype F]
      (V : Type) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
      (ω : LinearMap.BilinForm F V),
      ω.IsAlt → ω.Nondegenerate →
      ∀ (n r : ℕ), 0 < n → 0 < r → r ∣ n →
        Module.finrank F V = 2 * n →
        ∃ S : Set (Submodule F V),
          (∀ U ∈ S, Module.finrank F U = r) ∧
          (∀ U ∈ S, ∀ u ∈ U, ∀ v ∈ U, ω u v = 0) ∧
          (∀ U₁ ∈ S, ∀ U₂ ∈ S, U₁ ≠ U₂ → U₁ ⊓ U₂ = ⊥) ∧
          (∀ v : V, v ≠ 0 → ∃ U ∈ S, v ∈ U) := by
  intro F _ _ V _ _ _ ω halt hnd n r hn hr hdvd hdimV
  obtain ⟨d, hnd_eq⟩ := hdvd
  have hd : 0 < d := by
    by_contra h
    have : d = 0 := by omega
    rw [this, mul_zero] at hnd_eq
    omega
  -- Build finite field tower F ⊆ L ⊆ K with [L : F] = r and [K : L] = d
  let p : ℕ := ringChar F
  haveI hp_char : CharP F p := ringChar.charP F
  haveI hp_prime : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  haveI hr_nz : NeZero r := ⟨by omega⟩
  haveI hd_nz : NeZero d := ⟨by omega⟩
  let L : Type := FiniteField.Extension F p r
  haveI hL_char : CharP L p := charP_of_injective_algebraMap (algebraMap F L).injective p
  let K : Type := FiniteField.Extension L p d
  -- Give K the F-algebra structure via F → L → K
  letI algFK : Algebra F K := RingHom.toAlgebra ((algebraMap L K).comp (algebraMap F L))
  haveI htower : IsScalarTower F L K := IsScalarTower.of_algebraMap_eq' rfl
  have hfinFL : Module.finrank F L = r := FiniteField.finrank_extension F p r
  have hfinLK : Module.finrank L K = d := FiniteField.finrank_extension L p d
  haveI hFD_FK : FiniteDimensional F K := Module.Finite.trans L K
  have hfinFK : Module.finrank F K = n := by
    rw [← Module.finrank_mul_finrank F L K, hfinFL, hfinLK, hnd_eq]
  have hdimKK : Module.finrank F (K × K) = 2 * n := by
    rw [Module.finrank_prod, hfinFK]; omega
  -- Isometry between (K × K, traceSymp F K) and (V, ω) via stdSymp F n
  obtain ⟨⟨eV, heV⟩⟩ := exists_isometry_stdSymp n V ω halt hnd hdimV
  obtain ⟨⟨eK, heK⟩⟩ := exists_isometry_stdSymp n (K × K) (traceSymp F K)
    (traceSymp_isAlt F K) (traceSymp_nondegenerate F K) hdimKK
  let iso : (K × K) ≃ₗ[F] V := eK.trans eV.symm
  have hiso : ∀ u v : K × K, ω (iso u) (iso v) = traceSymp F K u v := by
    intro u v
    calc ω (iso u) (iso v) = stdSymp F n (eV (iso u)) (eV (iso v)) := (heV _ _).symm
      _ = stdSymp F n (eK u) (eK v) := by simp [iso]
      _ = traceSymp F K u v := heK u v
  -- Define L-lines in K × K as F-submodules
  let lineOf : K × K → Submodule F (K × K) := fun w =>
    { carrier := { z : K × K | ∃ c : L, z = (algebraMap L K c * w.1, algebraMap L K c * w.2) }
      add_mem' := by
        rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
        refine ⟨c₁ + c₂, ?_⟩
        ext <;> simp [map_add, add_mul]
      zero_mem' := ⟨0, by ext <;> simp⟩
      smul_mem' := by
        rintro a _ ⟨c, rfl⟩
        refine ⟨a • c, ?_⟩
        ext <;> simp [Algebra.smul_def, ← IsScalarTower.algebraMap_apply, map_mul, mul_assoc] }
  let S : Set (Submodule F V) := { U | ∃ w : K × K, w ≠ 0 ∧ U = (lineOf w).map iso.toLinearMap }
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · -- Every U ∈ S has F-dimension r
    rintro U ⟨w, hw, rfl⟩
    rw [LinearEquiv.finrank_map_eq]
    -- Show L ≃ₗ[F] lineOf w
    let emb : L →ₗ[F] lineOf w := {
      toFun := fun c => ⟨(algebraMap L K c * w.1, algebraMap L K c * w.2), ⟨c, rfl⟩⟩
      map_add' := fun c₁ c₂ => by
        apply Subtype.ext; ext <;> simp [map_add, add_mul]
      map_smul' := fun a c => by
        apply Subtype.ext; ext <;>
          simp [Algebra.smul_def, ← IsScalarTower.algebraMap_apply, map_mul, mul_assoc]
    }
    have hemb_inj : Function.Injective emb := by
      intro c₁ c₂ h
      have h1 : algebraMap L K c₁ * w.1 = algebraMap L K c₂ * w.1 :=
        congr_arg (fun z => z.1.1) h
      have h2 : algebraMap L K c₁ * w.2 = algebraMap L K c₂ * w.2 :=
        congr_arg (fun z => z.1.2) h
      have hne : w.1 ≠ 0 ∨ w.2 ≠ 0 := by
        by_contra hboth
        push_neg at hboth
        exact hw (Prod.ext hboth.1 hboth.2)
      rcases hne with hw1 | hw2
      · exact (algebraMap L K).injective (mul_right_cancel₀ hw1 h1)
      · exact (algebraMap L K).injective (mul_right_cancel₀ hw2 h2)
    have hemb_surj : Function.Surjective emb := by
      rintro ⟨z, ⟨c, rfl⟩⟩
      exact ⟨c, rfl⟩
    have heq := (LinearEquiv.ofBijective emb ⟨hemb_inj, hemb_surj⟩).finrank_eq
    rw [← heq, hfinFL]
  · -- Every U ∈ S is totally isotropic
    rintro U ⟨w, _, rfl⟩ u hu v hv
    rcases hu with ⟨u', ⟨c₁, rfl⟩, rfl⟩
    rcases hv with ⟨v', ⟨c₂, rfl⟩, rfl⟩
    change ω (iso _) (iso _) = 0
    rw [hiso]
    simp only [traceSymp, LinearMap.mk₂_apply]
    have hzero : (algebraMap L K c₁ * w.1) * (algebraMap L K c₂ * w.2) -
        (algebraMap L K c₁ * w.2) * (algebraMap L K c₂ * w.1) = 0 := by ring
    rw [hzero, map_zero]
  · -- Distinct U₁, U₂ ∈ S intersect trivially
    rintro U₁ ⟨w₁, hw₁, rfl⟩ U₂ ⟨w₂, hw₂, rfl⟩ hne
    rw [eq_bot_iff]
    rintro z ⟨hz1, hz2⟩
    rcases hz1 with ⟨z', hz'1, rfl⟩
    rcases hz2 with ⟨z'', hz''2, hz''eq⟩
    have hz_eq : z'' = z' := iso.injective hz''eq
    rw [hz_eq] at hz''2
    by_contra hz0
    have hz'0 : z' ≠ 0 := fun h => hz0 (by simp [h])
    rcases hz'1 with ⟨c₁, hc₁⟩
    rcases hz''2 with ⟨c₂, hc₂⟩
    have hc₁0 : c₁ ≠ 0 := fun h => hz'0 (by rw [hc₁, h]; simp)
    have hc₂0 : c₂ ≠ 0 := fun h => hz'0 (by rw [hc₂, h]; simp)
    -- Show lineOf w₁ = lineOf w₂, contradicting hne!
    have hline_eq : lineOf w₁ = lineOf w₂ := by
      have hw12 : w₁ = (algebraMap L K (c₁⁻¹ * c₂) * w₂.1, algebraMap L K (c₁⁻¹ * c₂) * w₂.2) := by
        have hfst : algebraMap L K c₁ * w₁.1 = algebraMap L K c₂ * w₂.1 :=
          congr_arg Prod.fst (hc₁.symm.trans hc₂)
        have hsnd : algebraMap L K c₁ * w₁.2 = algebraMap L K c₂ * w₂.2 :=
          congr_arg Prod.snd (hc₁.symm.trans hc₂)
        have hc1K : algebraMap L K c₁ ≠ 0 := by
          intro h; exact hc₁0 ((algebraMap L K).injective (by simpa using h))
        ext
        · calc w₁.1 = (algebraMap L K c₁)⁻¹ * (algebraMap L K c₁ * w₁.1) := by
                rw [inv_mul_cancel_left₀ hc1K]
            _ = (algebraMap L K c₁)⁻¹ * (algebraMap L K c₂ * w₂.1) := by rw [hfst]
            _ = algebraMap L K (c₁⁻¹ * c₂) * w₂.1 := by
                rw [map_mul, map_inv₀ (algebraMap L K), mul_assoc]
        · calc w₁.2 = (algebraMap L K c₁)⁻¹ * (algebraMap L K c₁ * w₁.2) := by
                rw [inv_mul_cancel_left₀ hc1K]
            _ = (algebraMap L K c₁)⁻¹ * (algebraMap L K c₂ * w₂.2) := by rw [hsnd]
            _ = algebraMap L K (c₁⁻¹ * c₂) * w₂.2 := by
                rw [map_mul, map_inv₀ (algebraMap L K), mul_assoc]
      ext x
      constructor
      · rintro ⟨c, rfl⟩
        refine ⟨c * (c₁⁻¹ * c₂), ?_⟩
        rw [hw12]; ext <;> simp [map_mul, mul_assoc]
      · rintro ⟨c, rfl⟩
        refine ⟨c * (c₂⁻¹ * c₁), ?_⟩
        have hw21 : w₂ = (algebraMap L K (c₂⁻¹ * c₁) * w₁.1, algebraMap L K (c₂⁻¹ * c₁) * w₁.2) := by
          have hc12 : (c₂⁻¹ * c₁) * (c₁⁻¹ * c₂) = 1 := by
            calc (c₂⁻¹ * c₁) * (c₁⁻¹ * c₂) = c₂⁻¹ * (c₁ * c₁⁻¹) * c₂ := by ring
              _ = c₂⁻¹ * 1 * c₂ := by rw [mul_inv_cancel₀ hc₁0]
              _ = 1 := by rw [mul_one, inv_mul_cancel₀ hc₂0]
          rw [hw12]
          ext <;> simp [← mul_assoc, ← map_mul, hc12]
        rw [hw21]; ext <;> simp [map_mul, mul_assoc]
    exact hne (by rw [hline_eq])
  · -- Every nonzero v ∈ V lies in some U ∈ S
    intro v hv
    let w : K × K := iso.symm v
    have hw : w ≠ 0 := fun h => hv (by have := congr_arg iso h; simpa [w] using this)
    refine ⟨(lineOf w).map iso.toLinearMap, ⟨w, hw, rfl⟩, ⟨w, ⟨1, by simp⟩, by simp [w]⟩⟩

end OMA.P_mo_210745

theorem OMA.solution : type_of% @OMA.S_mo_210745.main := OMA.P_mo_210745.proof_main
