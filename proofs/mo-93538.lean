import OMAStatements.S_mo_93538
import Mathlib

-- Problem: MathOverflow 93538
-- Statement: statements/mo-93538.lean (declaration OMA.S_mo_93538.main)
-- Credit: @mjkang-estrella

namespace OMA.S_mo_93538

open scoped NumberField
open NumberField

instance cyclotomic : IsCyclotomicExtension ({8} : Set ℕ) ℚ K :=
  CyclotomicField.isCyclotomicExtension 8 ℚ

noncomputable def z : K := IsCyclotomicExtension.zeta 8 ℚ K

lemma z_prim : IsPrimitiveRoot z 8 :=
  IsCyclotomicExtension.zeta_spec 8 ℚ K

lemma z_fourth : z ^ 4 = -1 := by
  have h : (z ^ 4) ^ 2 = 1 := by
    rw [← pow_mul]
    exact z_prim.pow_eq_one
  rcases sq_eq_one_iff.mp h with h | h
  · exact False.elim ((by decide : ¬ 8 ∣ 4) ((z_prim.pow_eq_one_iff_dvd 4).mp h))
  · exact h

noncomputable def s : K := z - z ^ 3

lemma s_sq : s ^ 2 = 2 := by
  unfold s
  linear_combination (z ^ 2 - 2) * z_fourth

lemma z_mul_s : z * s = 1 + z ^ 2 := by
  unfold s
  linear_combination -z_fourth

noncomputable def u : K := z * (1 + s)

lemma unit_ne_zero {x : K} (hx : IsIntegerUnit x) : x ≠ 0 := by
  obtain ⟨v, rfl⟩ := hx
  exact (v.isUnit.map (algebraMap (𝓞 K) K)).ne_zero

lemma unit_integral {x : K} (hx : IsIntegerUnit x) : IsIntegral ℤ x := by
  obtain ⟨v, rfl⟩ := hx
  exact (v : 𝓞 K).property

lemma unit_map {x : K} (hx : IsIntegerUnit x) (g : G) : IsIntegerUnit (g x) := by
  obtain ⟨v, rfl⟩ := hx
  refine ⟨Units.map (RingOfIntegers.mapRingHom g.toRingHom) v, ?_⟩
  rfl

lemma unit_div {x y : K} (hx : IsIntegerUnit x) (hy : IsIntegerUnit y) :
    IsIntegerUnit (x / y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  refine ⟨a / b, ?_⟩
  let f := (algebraMap (𝓞 K) K).toMonoidHom
  change f (↑(a / b)) = f ↑a / f ↑b
  rw [← Units.coe_map, map_div, Units.val_div_eq_div_val, Units.coe_map, Units.coe_map]

lemma u_unit : IsIntegerUnit u := by
  have hz : IsIntegral ℤ z := by
    apply IsIntegral.of_pow (n := 8) (by decide)
    rw [z_prim.pow_eq_one]
    exact isIntegral_one
  have hs : IsIntegral ℤ s := hz.sub (hz.pow 3)
  let a : 𝓞 K := ⟨u, hz.mul (isIntegral_one.add hs)⟩
  let b : 𝓞 K := ⟨(-z ^ 3) * (s - 1), (hz.pow 3).neg.mul (hs.sub isIntegral_one)⟩
  have hab : a * b = 1 := by
    apply RingOfIntegers.ext
    change u * ((-z ^ 3) * (s - 1)) = 1
    calc
      _ = -(z ^ 4) * (s ^ 2 - 1) := by unfold u; ring
      _ = 1 := by rw [z_fourth, s_sq]; norm_num
  exact ⟨Units.mkOfMulEqOne a b hab, rfl⟩

noncomputable def galUnits : G ≃* (ZMod 8)ˣ :=
  IsCyclotomicExtension.autEquivPow K (Polynomial.cyclotomic.irreducible_rat (by decide))

def three : (ZMod 8)ˣ := ZMod.unitOfCoprime 3 (by decide)

noncomputable def tau : G := galUnits.symm three

lemma tau_z : tau z = z ^ 3 := by
  have h := z_prim.autToPow_spec ℚ tau
  change z ^ ((galUnits tau : (ZMod 8)ˣ) : ZMod 8).val = tau z at h
  rw [show galUnits tau = three from galUnits.apply_symm_apply three] at h
  exact h.symm

lemma tau_s : tau s = -s := by
  simp only [s, map_sub, map_pow, tau_z]
  rw [← pow_mul]
  change z ^ 3 - z ^ 9 = -(z - z ^ 3)
  have hz9 : z ^ 9 = z := by
    calc
      z ^ 9 = z ^ 8 * z := by ring
      _ = z := by rw [z_prim.pow_eq_one, one_mul]
  rw [hz9]
  ring

lemma tau_order : orderOf tau = 2 := by
  rw [← galUnits.orderOf_eq tau]
  rw [show galUnits tau = three from galUnits.apply_symm_apply three]
  exact orderOf_eq_prime (by decide) (by decide)

lemma gal_units_card : Fintype.card (ZMod 8)ˣ = 4 := by
  rw [ZMod.card_units_eq_totient]
  decide

lemma gal_units_sq (a : (ZMod 8)ˣ) : a ^ 2 = 1 :=
  (by decide : ∀ b : (ZMod 8)ˣ, b ^ 2 = 1) a

lemma gal_not_cyclic : ¬ IsCyclic G := by
  intro h
  have hc : IsCyclic (ZMod 8)ˣ := galUnits.isCyclic.mp h
  let := hc
  obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := (ZMod 8)ˣ)
  have hcard : orderOf a = 4 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers ha, Nat.card_eq_fintype_card, gal_units_card]
  have hdvd := orderOf_dvd_of_pow_eq_one (gal_units_sq a)
  rw [hcard] at hdvd
  exact (by decide : ¬ 4 ∣ 2) hdvd

-- Place the chosen automorphism at the distinguished index.
noncomputable def indexEquiv : Fin 4 ≃ G :=
  let e : Fin 4 ≃ G :=
    (Fintype.equivFinOfCardEq gal_units_card).symm.trans galUnits.symm.toEquiv
  (Equiv.swap 0 (e.symm tau)).trans e

lemma index_zero : indexEquiv 0 = tau := by
  unfold indexEquiv
  simp

noncomputable def regularPerm : G →* Equiv.Perm G where
  toFun g := Equiv.mulLeft g
  map_one' := Equiv.ext fun x => one_mul x
  map_mul' g h := Equiv.ext fun x => mul_assoc g h x

noncomputable def perm : G →* Equiv.Perm (Fin 4) :=
  indexEquiv.symm.permCongrHom.toMonoidHom.comp regularPerm

lemma index_perm (g : G) (i : Fin 4) : indexEquiv (perm g i) = g * indexEquiv i := by
  change indexEquiv (indexEquiv.symm (g * indexEquiv i)) = g * indexEquiv i
  exact indexEquiv.apply_symm_apply _

lemma perm_injective : Function.Injective perm := by
  intro g h heq
  have hi := congrArg (fun p : Equiv.Perm (Fin 4) => indexEquiv (p (indexEquiv.symm 1))) heq
  simpa only [index_perm, Equiv.apply_symm_apply, mul_one] using hi

noncomputable def D (g : G) : K := u / g u

lemma D_unit (g : G) : IsIntegerUnit (D g) :=
  unit_div u_unit (unit_map u_unit g)

lemma D_one : D 1 = 1 := by
  change u / u = 1
  exact div_self (unit_ne_zero u_unit)

-- The quotient construction twists the regular action by the same factor at every index.
lemma D_cocycle (g h : G) : D g * g (D h) = D (g * h) := by
  simp only [D, map_div₀, AlgEquiv.mul_apply]
  have hg : g u ≠ 0 := unit_ne_zero (unit_map u_unit g)
  rw [div_mul_div_comm, mul_comm (g u) (g (h u)), mul_div_mul_right _ _ hg]

lemma D_tau_formula : D tau = z ^ 2 * (3 + 2 * s) := by
  unfold D
  apply (div_eq_iff (unit_ne_zero (unit_map u_unit tau))).mpr
  have hfactor : (3 + 2 * s) * (1 - s) = -(1 + s) := by
    linear_combination -2 * s_sq
  calc
    u = z * z ^ 4 * ((3 + 2 * s) * (1 - s)) := by
      rw [z_fourth, hfactor]
      unfold u
      ring
    _ = (z ^ 2 * (3 + 2 * s)) * tau u := by
      simp only [u, map_mul, map_add, map_one, tau_z, tau_s]
      ring

lemma D_tau_sq : D tau ^ 2 = -17 - 12 * s := by
  rw [D_tau_formula]
  calc
    _ = z ^ 4 * (9 + 12 * s + 4 * s ^ 2) := by ring
    _ = _ := by rw [z_fourth, s_sq]; ring

lemma tau_moves_D : tau (D tau) ≠ D tau := by
  intro h
  have h' := congrArg (fun y : K => tau y) D_tau_sq
  simp only [map_pow, map_sub, map_neg, map_ofNat, map_mul, h, tau_s] at h'
  have hz : s = 0 := by linear_combination (D_tau_sq - h') / 24
  have hs := s_sq
  rw [hz] at hs
  norm_num at hs

lemma D_tau_adjoin : IntermediateField.adjoin ℚ ({D tau} : Set K) = ⊤ := by
  let L := IntermediateField.adjoin ℚ ({D tau} : Set K)
  have hx : D tau ∈ L := IntermediateField.mem_adjoin_of_mem ℚ (Set.mem_singleton _)
  -- Recover s, the square of the primitive root, and then the root itself.
  have hsEq : s = -(D tau ^ 2 + 17) / 12 := by
    apply (eq_div_iff (by norm_num : (12 : K) ≠ 0)).mpr
    linear_combination D_tau_sq
  have hs : s ∈ L := by
    rw [hsEq]
    exact L.div_mem (L.neg_mem (L.add_mem (pow_mem hx 2) (L.natCast_mem 17)))
      (L.natCast_mem 12)
  have hz₂Eq : z ^ 2 = D tau * (3 - 2 * s) := by
    rw [D_tau_formula]
    linear_combination 4 * z ^ 2 * s_sq
  have hz₂ : z ^ 2 ∈ L := by
    rw [hz₂Eq]
    exact L.mul_mem hx (L.sub_mem (L.natCast_mem 3) (L.mul_mem (L.natCast_mem 2) hs))
  have hzEq : z = ((z ^ 2 + 1) * s) / 2 := by
    apply (eq_div_iff (by norm_num : (2 : K) ≠ 0)).mpr
    linear_combination s * z_mul_s - z * s_sq
  have hz : z ∈ L := by
    rw [hzEq]
    exact L.div_mem (L.mul_mem (L.add_mem hz₂ L.one_mem) hs) (L.natCast_mem 2)
  have htop : IntermediateField.adjoin ℚ ({z} : Set K) = ⊤ :=
    IntermediateField.adjoin_eq_top_of_algebra ℚ _
      (IsCyclotomicExtension.adjoin_primitive_root_eq_top z_prim)
  apply top_unique
  rw [← htop]
  exact IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hz)

theorem counterexample :
    ∃ (d : Fin 4 → K) (ρ : G →* Equiv.Perm (Fin 4)) (τ : G),
      IsGalois ℚ K ∧
      (∀ σ γ : G, Commute σ γ) ∧
      Function.Injective ρ ∧
      IntermediateField.adjoin ℚ (Set.range d) = ⊤ ∧
      (∀ i, IsIntegral ℤ (d i)) ∧
      (∀ i (σ : G), σ (d i) ≠ 0 ∧ IsIntegerUnit (d i / σ (d i))) ∧
      IsIntegerUnit (d 0) ∧
      τ (d 0) ≠ d 0 ∧
      ((∏ a ∈ Finset.range (orderOf τ), (τ ^ (a + 1)) (d 0)) = 1 ∨
       (∏ a ∈ Finset.range (orderOf τ), (τ ^ (a + 1)) (d 0)) = -1) ∧
      (∀ i, d 0 * τ (d i) = d (ρ τ i) ∨
            d 0 * τ (d i) = -d (ρ τ i)) ∧
      let L := IntermediateField.adjoin ℚ ({d 0} : Set K)
      ¬ IsCyclic (L ≃ₐ[ℚ] L) := by
  let d : Fin 4 → K := fun i => D (indexEquiv i)
  have hd : d 0 = D tau := congrArg D index_zero
  have hsingle : IntermediateField.adjoin ℚ ({d 0} : Set K) = ⊤ := by
    rw [hd, D_tau_adjoin]
  have hnorm : D tau * tau (D tau) = 1 := by
    have h := D_cocycle tau tau
    rw [← pow_two, ← tau_order, pow_orderOf_eq_one, D_one] at h
    exact h
  refine ⟨d, perm, tau, IsCyclotomicExtension.isGalois {8} ℚ K, ?_, perm_injective, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g h
    apply galUnits.injective
    simp only [map_mul, mul_comm (galUnits g) (galUnits h)]
  · apply top_unique
    rw [← hsingle]
    exact IntermediateField.adjoin.mono ℚ _ _ (Set.singleton_subset_iff.mpr (Set.mem_range_self 0))
  · intro i
    exact unit_integral (D_unit _)
  · intro i σ
    have h := unit_map (D_unit (indexEquiv i)) σ
    exact ⟨unit_ne_zero h, unit_div (D_unit _) h⟩
  · exact D_unit _
  · rw [hd]
    exact tau_moves_D
  · left
    rw [hd, tau_order, Finset.prod_range_succ, Finset.prod_range_one]
    change (tau ^ 1) (D tau) * (tau ^ 2) (D tau) = 1
    rw [pow_one, ← tau_order, pow_orderOf_eq_one]
    exact (mul_comm _ _).trans hnorm
  · intro i
    left
    change d 0 * tau (D (indexEquiv i)) = D (indexEquiv (perm tau i))
    rw [hd, index_perm]
    exact D_cocycle tau _
  · dsimp only
    intro hc
    let e := (IntermediateField.equivOfEq hsingle).trans IntermediateField.topEquiv
    exact gal_not_cyclic ((AlgEquiv.autCongr e).isCyclic.mp hc)

end OMA.S_mo_93538

theorem OMA.solution : type_of% @OMA.S_mo_93538.main := OMA.S_mo_93538.counterexample
