import OMAStatements.S_mo_65899

open scoped Manifold ContDiff
open Quaternion

namespace Counter65899

universe u v w

abbrev Q := ℍ[ℝ]
abbrev S := ↥(Metric.sphere (0 : Q) 1)
abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev C := ULift.{v} (Multiplicative (ZMod 3))
abbrev G := S × C.{v}
abbrev P := PUnit.{u+1}
abbrev M := ModelProd E P.{u}
abbrev V := ULift.{w} Q

noncomputable instance : NormedAddCommGroup M.{u} := inferInstanceAs (NormedAddCommGroup (E × P.{u}))
noncomputable instance : NormedSpace ℝ M.{u} := inferInstanceAs (NormedSpace ℝ (E × P.{u}))
instance : FiniteDimensional ℝ M.{u} := inferInstanceAs (FiniteDimensional ℝ (E × P.{u}))
noncomputable instance : InnerProductSpace ℝ V.{w} :=
  InnerProductSpace.induced (ULift.moduleEquiv : V.{w} ≃ₗ[ℝ] Q)
instance : FiniteDimensional ℝ V.{w} := (ULift.moduleEquiv : V.{w} ≃ₗ[ℝ] Q).symm.finiteDimensional

instance : Fact (Module.finrank ℝ Q = 3 + 1) := ⟨Quaternion.finrank_eq_four⟩

lemma norm_s (x : S) : ‖(x : Q)‖ = 1 := by
  simpa [Metric.mem_sphere, dist_zero_right] using x.property

@[local simp] lemma s_ne_zero (x : S) : (x : Q) ≠ 0 := by
  intro hx
  simpa [hx] using norm_s x

instance : LieGroup 𝓘(ℝ, E) ∞ S where
  contMDiff_mul := by
    have hc : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Q) ∞ (fun x : S => (x : Q)) :=
      contMDiff_coe_sphere
    have hm := (contDiff_mul : ContDiff ℝ ∞ (fun p : Q × Q => p.1 * p.2)).contMDiff
    exact (hm.comp ((hc.comp contMDiff_fst).prodMk_space (hc.comp contMDiff_snd))).codRestrict_sphere
      (fun x => (x.1 * x.2).property)
  contMDiff_inv := by
    have hc : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Q) ∞ (fun x : S => (x : Q)) :=
      contMDiff_coe_sphere
    let s : Q →ₗ[ℝ] Q := ⟨⟨star, star_add⟩, Quaternion.star_smul⟩
    have hs : ContMDiff 𝓘(ℝ, Q) 𝓘(ℝ, Q) ∞ (star : Q → Q) :=
      s.toContinuousLinearMap.contMDiff
    have hp (x : S) : star (x : Q) ∈ Metric.sphere (0 : Q) 1 := by
      simpa [Metric.mem_sphere, dist_zero_right, Quaternion.norm_star] using norm_s x
    have hi : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun x : S => (⟨star (x : Q), hp x⟩ : S)) :=
      (hs.comp hc).codRestrict_sphere (n := 3) hp
    convert hi using 1
    funext x
    apply Subtype.ext
    change (x : Q)⁻¹ = star (x : Q)
    simp [Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self]

instance : TopologicalSpace C.{v} := ⊥
instance : DiscreteTopology C.{v} := ⟨rfl⟩
instance : ChartedSpace P.{u} C.{v} := ChartedSpace.ofDiscreteTopology

lemma discrete_smooth {A B F D X Y : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [ChartedSpace X A] [ChartedSpace Y B]
    {I : ModelWithCorners ℝ F X} {J : ModelWithCorners ℝ D Y} (f : A → B) :
    ContMDiff I J ∞ f := by
  intro a
  apply (contMDiffAt_const (c := f a)).congr_of_eventuallyEq
  rw [nhds_discrete]
  exact Filter.eventually_pure.mpr rfl

instance : LieGroup 𝓘(ℝ, P.{u}) ∞ C.{v} where
  compatible := (IsManifold.of_discreteTopology ∞).compatible
  contMDiff_mul := discrete_smooth _
  contMDiff_inv := discrete_smooth _

instance : LieGroup 𝓘(ℝ, M.{u}) ∞ G.{v} := by
  have h : LieGroup (𝓘(ℝ, E).prod 𝓘(ℝ, P.{u})) ∞ G.{v} := inferInstance
  rw [← modelWithCornersSelf_prod] at h
  exact h

noncomputable def q : Q := ⟨-1/2, 1/2, 1/2, 1/2⟩

lemma q_cube : q ^ 3 = 1 := by
  have h : q * q = (⟨-1/2, -1/2, -1/2, -1/2⟩ : Q) := by
    change QuaternionAlgebra.mk _ _ _ _ = QuaternionAlgebra.mk _ _ _ _
    congr 1 <;> norm_num [q]
  rw [show q ^ 3 = q * q * q by noncomm_ring, h]
  change QuaternionAlgebra.mk _ _ _ _ = QuaternionAlgebra.mk 1 0 0 0
  congr 1 <;> norm_num [q]

noncomputable def r : S := ⟨q, by
  rw [Metric.mem_sphere, dist_zero_right]
  have h := congrArg norm q_cube
  simp only [norm_pow, norm_one] at h
  have hn := norm_nonneg q
  nlinarith [sq_nonneg (‖q‖ - 1), mul_nonneg (sq_nonneg (‖q‖ - 1)) hn]⟩

noncomputable def rho : C.{v} →* S where
  toFun c := r ^ (Multiplicative.toAdd c.down).val
  map_one' := by change r ^ (ZMod.val (0 : ZMod 3)) = 1; simp
  map_mul' a b := by
    have hr : r ^ 3 = 1 := Subtype.ext q_cube
    change r ^ ((Multiplicative.toAdd a.down + Multiplicative.toAdd b.down).val) = _
    rw [ZMod.val_add, ← pow_add]
    generalize (Multiplicative.toAdd a.down).val + (Multiplicative.toAdd b.down).val = n
    conv_rhs => rw [← Nat.mod_add_div n 3, pow_add, pow_mul, hr, one_pow, mul_one]

noncomputable def formula (g : G.{v}) (x : Q) : Q := (g.1 : Q) * x * ((rho g.2)⁻¹ : S).val

noncomputable instance : DistribMulAction G.{v} V.{w} where
  smul g x := ⟨formula g x.down⟩
  one_smul x := by apply ULift.down_injective; change formula.{v} 1 x.down = x.down; simp [formula]
  mul_smul g h x := by
    apply ULift.down_injective
    change formula (g*h) x.down = formula g (formula h x.down)
    simp [formula, mul_assoc]
  smul_zero g := by apply ULift.down_injective; change formula g 0 = 0; simp [formula]
  smul_add g x y := by
    apply ULift.down_injective
    change formula g (x.down+y.down) = formula g x.down + formula g y.down
    simp [formula, mul_add, add_mul]

lemma act (g : G.{v}) (x : V.{w}) : (g • x).down = (g.1 : Q) * x.down * ((rho g.2)⁻¹ : S).val := rfl

instance : SMulCommClass G.{v} ℝ V.{w} := ⟨fun g a x => by
  apply ULift.down_injective
  change formula g (a • x.down) = a • formula g x.down
  simp [formula]⟩

instance : IsIsometricSMul G.{v} V.{w} := ⟨fun g => Isometry.of_dist_eq fun x y => by
  change dist (g • x).down (g • y).down = dist x.down y.down
  simp only [act, dist_eq_norm, ← sub_mul, ← mul_sub, norm_mul, norm_s, one_mul, mul_one]⟩

instance : ContinuousSMul G.{v} V.{w} where
  continuous_smul := by
    change Continuous (fun p : G.{v} × V.{w} => ULift.up ((p.1.1 : Q) * p.2.down * ((rho p.1.2)⁻¹ : S).val))
    exact continuous_uliftUp.comp (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul
      (continuous_uliftDown.comp continuous_snd)).mul
      ((continuous_of_discreteTopology : Continuous (fun c : C.{v} => ((rho c)⁻¹ : S).val)).comp
        (continuous_snd.comp continuous_fst)))

noncomputable def diag : C.{v} →* G.{v} := rho.prod (MonoidHom.id C.{v})

noncomputable def H : Subgroup G.{v} := diag.range

lemma stab_one : MulAction.stabilizer G.{v} (1 : V.{w}) = H := by
  ext g
  change g • (1 : V.{w}) = 1 ↔ ∃ c : C.{v}, (rho c, c) = g
  rw [← ULift.down_inj, act]
  change (g.1 : Q) * 1 * ((rho g.2)⁻¹ : S).val = 1 ↔ _
  rw [mul_one]
  constructor
  · intro h
    refine ⟨g.2, Prod.ext (Subtype.ext ?_) rfl⟩
    simpa [mul_assoc] using (congrArg (fun x : Q => x * (rho g.2 : Q)) h).symm
  · rintro ⟨c, rfl⟩
    simp

lemma card_H : Nat.card H.{v} = 3 := by
  have hi : Function.Injective diag.{v} := fun _ _ h => congrArg Prod.snd h
  change Nat.card (Set.range diag.{v}) = 3
  rw [Nat.card_congr (Equiv.ofInjective diag hi).symm, Nat.card_congr Equiv.ulift]
  exact Nat.card_zmod 3

lemma principal : OMA.S_mo_65899.IsPrincipalIsotropy V.{w} H.{v} := by
  refine ⟨({0} : Set V.{w})ᶜ, isClosed_singleton.isOpen_compl, dense_compl_singleton 0, ?_⟩
  intro x hx
  have hx0 : x.down ≠ 0 := by
    intro he
    exact hx (Set.mem_singleton_iff.mpr (ULift.down_injective he))
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr (fun h => hx0 (congrArg ULift.down h))
  let a : S := ⟨‖x‖⁻¹ • x.down, by
    simp [norm_smul, hn]⟩
  let g : G.{v} := (a, 1)
  have he : x = ‖x‖ • (g • (1 : V.{w})) := by
    apply ULift.down_injective
    change x.down = ‖x‖ • (g • (1 : V.{w})).down
    rw [act]
    simp [g, a, smul_smul, hn]
  refine ⟨g, ?_⟩
  conv_lhs => rw [he]
  have hs (y : V.{w}) : MulAction.stabilizer G.{v} (‖x‖ • y) = MulAction.stabilizer G.{v} y := by
    ext k
    change k • (‖x‖ • y) = ‖x‖ • y ↔ k • y = y
    rw [smul_comm]
    exact ⟨fun h => (smul_right_injective V.{w} hn) h, congrArg (‖x‖ • ·)⟩
  rw [hs, MulAction.stabilizer_smul_eq_stabilizer_map_conj, stab_one]

lemma chain_trivial {L : Subgroup G.{v}} (hL : L ≤ H)
    (hZ : OMA.S_mo_65899.IsIteratedZ2Extension L) : L = ⊥ := by
  obtain ⟨n, K, h0, hlast, hk⟩ := hZ
  cases n with
  | zero => exact hlast.symm.trans h0
  | succ n =>
    exfalso
    have hm := Fin.monotone_iff_le_succ.mpr (fun i => (hk i).1)
    let i : Fin (n + 1) := 0
    have h1 : K i.succ ≤ H := (hm (Fin.le_last _)).trans (hlast ▸ hL)
    have hd := (K i.castSucc).relIndex_dvd_card (K i.succ)
    rw [(hk i).2] at hd
    have hh := hd.trans (Subgroup.card_dvd_of_le h1)
    rw [card_H] at hh
    exact (by decide : ¬ (2 : ℕ) ∣ 3) hh

noncomputable def j : Q := ⟨0, 1, 0, 0⟩

lemma not_fixed : (ULift.up j : V.{w}) ∉ MulAction.fixedPoints H.{v} V.{w} := by
  intro h
  let c : C.{v} := ⟨Multiplicative.ofAdd 1⟩
  let k : H.{v} := ⟨diag c, ⟨c, rfl⟩⟩
  have hh := congrArg ULift.down (h k)
  change (rho c : Q) * j * ((rho c)⁻¹ : S).val = j at hh
  have hc : rho c = r := by change r ^ 1 = r; simp
  have he : (rho c : Q) * j = j * (rho c : Q) := by
    simpa [mul_assoc] using congrArg (fun z : Q => z * (rho c : Q)) hh
  rw [hc] at he
  change q * j = j * q at he
  have hj₁ : q * j = (⟨-1/2, -1/2, 1/2, -1/2⟩ : Q) := by
    change QuaternionAlgebra.mk _ _ _ _ = QuaternionAlgebra.mk _ _ _ _
    congr 1 <;> norm_num [q, j]
  have hj₂ : j * q = (⟨-1/2, -1/2, -1/2, 1/2⟩ : Q) := by
    change QuaternionAlgebra.mk _ _ _ _ = QuaternionAlgebra.mk _ _ _ _
    congr 1 <;> norm_num [q, j]
  rw [hj₁, hj₂] at he
  have hf := congrArg (fun z : Q => z.imJ) he
  change (1/2 : ℝ) = -1/2 at hf
  norm_num at hf

lemma bot_fixes {A B : Type*} [Group A] [MulAction A B] (x : B) :
    x ∈ MulAction.fixedPoints (↥(⊥ : Subgroup A)) B := by
  intro k
  change (k : A) • x = x
  rw [Subgroup.mem_bot.mp k.property, one_smul]

end Counter65899

open Counter65899

set_option synthInstance.maxHeartbeats 200000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_65899.main) := by
  intro h
  have hn : H ≠ ⊥ := by
    intro e
    have hc := card_H
    rw [e] at hc
    simp at hc
  obtain ⟨L, hL, hZ, hf⟩ := h M G V H hn principal
  rw [chain_trivial hL hZ] at hf
  apply not_fixed
  rw [← hf]
  exact bot_fixes _
