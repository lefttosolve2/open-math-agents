import OMAStatements.S_mo_130089
import Mathlib.Algebra.Field.TransferInstance
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA.R_mo_130089_R1

open OMA.S_mo_130089

/-!
# Reduction of `mo-130089` (Orders in Number Fields vs Subrings of `ℤ^n`)

We prove an **exact equivalence reduction** (`main ↔ H1 ∧ H2`) of MO 130089:
1. **Unconditional Resolution of `r = 0` (`subringCount_one`):** For every ring `R`,
   `subringCount R 1 = 1` (since `⊤` is the unique subring of index `1`).
2. **Unconditional Resolution of Degree `1` (`finrank = 1`, `subringCount_finrank_one`):**
   Every unital subring of `𝒪_K` equals `⊤`, so `subringCount (𝒪_K) (p ^ r) = 0` for `r ≥ 1`.
3. **Unconditional Resolution of Degree `2` (`finrank = 2`, ALL quadratic number fields, ALL `p, r`):**
   - Using an explicit `SL(2, ℤ)` Bézout change of basis sending `1 ∈ 𝒪_K` to `(1, 0) ∈ ℤ × ℤ`,
     proves that `𝒪_K` has **at most one** unital subring of any given index `m ≥ 1`
     (`subringCount_finrank_two_le_one`).
   - Exhibits the explicit congruence subring `{f : Fin 2 → ℤ | (m : ℤ) ∣ f 0 - f 1}` of index `m`
     in `Fin 2 → ℤ`, proving `1 ≤ subringCount (Fin 2 → ℤ) m` (`one_le_subringCount_fin2`).
4. **Universe-Level Invariance & Exact Equivalence (`reduction_mp`, `main`):**
   Shows `subringCount`, `Module.finrank ℚ`, and `NumberField.discr` are invariant under ring
   isomorphisms, allowing `H1` and `H2` to live cleanly in `Type` (`Type 0`) while still implying
   `OMA.S_mo_130089.main` at every universe level via `Shrink.{0} K`. Splits the remaining regime
   `3 ≤ Module.finrank ℚ K` and `1 ≤ r` equivalently into:
   - `H1`: Provable index-`p` étale `𝔽_p`-algebra case (`r = 1`, `3 ≤ Module.finrank ℚ K`).
   - `H2`: Open higher-power core (`2 ≤ r`, `3 ≤ Module.finrank ℚ K`).
-/

/-- Additive group isomorphisms preserve subgroup index. -/
lemma addSubgroup_index_map_equiv {G G' : Type*} [AddGroup G] [AddGroup G']
    (e : G ≃+ G') (A : AddSubgroup G) :
    (A.map e.toAddMonoidHom).index = A.index := by
  have hcomap : (A.map e.toAddMonoidHom).comap e.toAddMonoidHom = A := by
    ext x
    constructor
    · rintro ⟨y, hy, hyx⟩
      rwa [← e.injective hyx]
    · intro hx
      exact ⟨x, hx, rfl⟩
  have hidx := AddSubgroup.index_comap_of_surjective (A.map e.toAddMonoidHom)
    (f := e.toAddMonoidHom) e.surjective
  rw [hcomap] at hidx
  exact hidx.symm

/-- Ring isomorphisms preserve `subringCount`. -/
lemma subringCount_eq_of_ringEquiv {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) (m : ℕ) :
    subringCount R m = subringCount S m := by
  dsimp only [subringCount]
  let φ : Subring R ≃ Subring S :=
    { toFun := fun A => A.map e.toRingHom
      invFun := fun B => B.comap e.toRingHom
      left_inv := fun A => by
        ext x
        simp only [Subring.mem_comap, Subring.mem_map]
        exact ⟨fun ⟨y, hy, hyx⟩ => by rwa [← e.injective hyx], fun hx => ⟨x, hx, rfl⟩⟩
      right_inv := fun B => by
        ext y
        simp only [Subring.mem_map, Subring.mem_comap]
        exact ⟨fun ⟨x, hx, hxy⟩ => by rwa [← hxy], fun hy => ⟨e.symm y, by simpa using hy, e.apply_symm_apply y⟩⟩ }
  have hmem : ∀ A : Subring R, (φ A).toAddSubgroup.index = m ↔ A.toAddSubgroup.index = m := by
    intro A
    have hmap : (φ A).toAddSubgroup = A.toAddSubgroup.map e.toAddEquiv.toAddMonoidHom := by
      ext y; rfl
    rw [hmap, addSubgroup_index_map_equiv e.toAddEquiv A.toAddSubgroup]
  have himg : φ '' {A : Subring R | A.toAddSubgroup.index = m} =
      {B : Subring S | B.toAddSubgroup.index = m} := by
    ext B
    constructor
    · rintro ⟨A, hA, rfl⟩
      exact (hmem A).mpr hA
    · intro hB
      refine ⟨φ.symm B, ?_, φ.apply_symm_apply B⟩
      exact (hmem (φ.symm B)).mp (by simpa using hB)
  rw [← himg, φ.injective.injOn.encard_image]

/-- For any ring `R`, `⊤` is the unique subring of index `1`, so `subringCount R 1 = 1`. -/
lemma subringCount_one (R : Type*) [Ring R] : subringCount R 1 = 1 := by
  dsimp only [subringCount]
  have hset : {S : Subring R | S.toAddSubgroup.index = 1} = {⊤} := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, AddSubgroup.index_eq_one]
    constructor
    · intro h
      ext x
      have hx : x ∈ S.toAddSubgroup := by rw [h]; trivial
      exact ⟨fun _ => trivial, fun _ => hx⟩
    · rintro rfl
      rfl
  rw [hset, Set.encard_singleton]

/-- `1` is primitive in `NumberField.RingOfIntegers K`: if `d • x = 1` for `d ≥ 1`, then `d = 1`. -/
lemma one_primitive_in_ringOfIntegers (K : Type*) [Field K] [NumberField K]
    {d : ℕ} (hd : 1 ≤ d) {x : NumberField.RingOfIntegers K} (hx : (d : ℤ) • x = 1) :
    d = 1 := by
  have hx_val : ((d : ℚ) : K) * (x : K) = 1 := by
    have h := congrArg (algebraMap (NumberField.RingOfIntegers K) K) hx
    rw [zsmul_eq_mul, map_mul, map_intCast, map_one, Int.cast_natCast] at h
    have hdq : ((d : ℚ) : K) = (d : K) := by push_cast; rfl
    rw [hdq]
    exact h
  have hx_eq : (x : K) = algebraMap ℚ K ((d : ℚ)⁻¹) := by
    have h1 : (x : K) = ((d : ℚ) : K)⁻¹ := eq_inv_of_mul_eq_one_right hx_val
    rw [h1, map_inv₀]
    rfl
  have hint_K : IsIntegral ℤ (algebraMap ℚ K ((d : ℚ)⁻¹)) := by
    rw [← hx_eq]
    exact x.2
  have hint_Q : IsIntegral ℤ ((d : ℚ)⁻¹) :=
    (isIntegral_algebraMap_iff (algebraMap ℚ K).injective).mp hint_K
  obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_Q
  have hcd : (c : ℤ) * (d : ℤ) = 1 := by
    have hq : ((c * (d : ℤ) : ℤ) : ℚ) = 1 := by
      have hdq_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      have hc' : (c : ℚ) = (d : ℚ)⁻¹ := hc
      rw [hc', inv_mul_cancel₀ hdq_ne]
    exact_mod_cast hq
  have hnat : c.natAbs * d = 1 := by
    have := congrArg Int.natAbs hcd
    simpa [Int.natAbs_mul] using this
  exact Nat.eq_one_of_mul_eq_one_left hnat

/-- In `ℤ`, the subgroup `AddSubgroup.zmultiples (m : ℤ)` has index `m` for every `m ≥ 1`. -/
lemma index_zmultiples_int {m : ℕ} (hm : 1 ≤ m) :
    (AddSubgroup.zmultiples (m : ℤ)).index = m := by
  have : NeZero m := ⟨by omega⟩
  let φ : ℤ →+ ZMod m := Int.castAddHom (ZMod m)
  have hker : φ.ker = AddSubgroup.zmultiples (m : ℤ) := by
    ext x
    simp only [AddMonoidHom.mem_ker, φ, Int.coe_castAddHom, ZMod.intCast_zmod_eq_zero_iff_dvd,
      AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul, dvd_iff_exists_eq_mul_left]
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k, hk.symm⟩
    · rintro ⟨k, hk⟩; exact ⟨k, hk.symm⟩
  have hsurj : Function.Surjective φ := by
    intro c
    refine ⟨(c.val : ℤ), ?_⟩
    simp [φ]
  have hequiv : (ℤ ⧸ AddSubgroup.zmultiples (m : ℤ)) ≃+ ZMod m := by
    rw [← hker]
    exact QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj
  rw [AddSubgroup.index, Nat.card_congr hequiv.toEquiv, Nat.card_eq_fintype_card, ZMod.card]

/-- In `ℤ`, for any `m ≥ 1`, `AddSubgroup.zmultiples (m : ℤ)` is the unique subgroup of index `m`. -/
lemma int_addSubgroup_eq_zmultiples_of_index {J : AddSubgroup ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hidx : J.index = m) : J = AddSubgroup.zmultiples (m : ℤ) := by
  have hle : AddSubgroup.zmultiples (m : ℤ) ≤ J := by
    rw [AddSubgroup.zmultiples_le]
    have hmem : J.index • (1 : ℤ) ∈ J := AddSubgroup.nsmul_index_mem J 1
    simpa [hidx] using hmem
  let q : (ℤ ⧸ AddSubgroup.zmultiples (m : ℤ)) →+ (ℤ ⧸ J) :=
    QuotientAddGroup.map (AddSubgroup.zmultiples (m : ℤ)) J (AddMonoidHom.id ℤ) (by simpa using hle)
  have hq_surj : Function.Surjective q := by
    intro y
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective J y
    exact ⟨QuotientAddGroup.mk x, rfl⟩
  have hcard_z : Nat.card (ℤ ⧸ AddSubgroup.zmultiples (m : ℤ)) = m := by
    rw [← AddSubgroup.index, index_zmultiples_int hm]
  have hcard_J : Nat.card (ℤ ⧸ J) = m := by
    rw [← AddSubgroup.index, hidx]
  have hfin_z : Finite (ℤ ⧸ AddSubgroup.zmultiples (m : ℤ)) :=
    Nat.finite_of_card_ne_zero (by omega)
  have hfin_J : Finite (ℤ ⧸ J) :=
    Nat.finite_of_card_ne_zero (by omega)
  have : Fintype (ℤ ⧸ AddSubgroup.zmultiples (m : ℤ)) := Fintype.ofFinite _
  have : Fintype (ℤ ⧸ J) := Fintype.ofFinite _
  have hcard_eq : Fintype.card (ℤ ⧸ AddSubgroup.zmultiples (m : ℤ)) = Fintype.card (ℤ ⧸ J) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_z, hcard_J]
  have hq_inj : Function.Injective q :=
    ((Fintype.bijective_iff_surjective_and_card q).mpr ⟨hq_surj, hcard_eq⟩).1
  refine le_antisymm ?_ hle
  intro x hx
  have hqx : q (QuotientAddGroup.mk x) = q 0 := by
    rw [map_zero]
    change (QuotientAddGroup.mk x : ℤ ⧸ J) = 0
    exact (QuotientAddGroup.eq_zero_iff x).mpr hx
  have hmk0 : (QuotientAddGroup.mk x : ℤ ⧸ AddSubgroup.zmultiples (m : ℤ)) = 0 := hq_inj hqx
  exact (QuotientAddGroup.eq_zero_iff x).mp hmk0

/-- Unconditional resolution of degree `1`: every unital subring of `𝒪_K` equals `⊤`. -/
lemma subringCount_finrank_one (K : Type*) [Field K] [NumberField K]
    (h1 : Module.finrank ℚ K = 1) {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    subringCount (NumberField.RingOfIntegers K) (p ^ r) ≤
      subringCount (Fin (Module.finrank ℚ K) → ℤ) (p ^ r) := by
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers K)) = 1 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, NumberField.RingOfIntegers.rank K, h1]
  let b := (NumberField.RingOfIntegers.basis K).reindex (Fintype.equivFinOfCardEq hcard)
  let e : NumberField.RingOfIntegers K ≃+ ℤ :=
    b.equivFun.toAddEquiv.trans (AddEquiv.funUnique (Fin 1) ℤ)
  have he1_abs : (e 1).natAbs = 1 := by
    let d : ℕ := (e 1).natAbs
    have hd_pos : 1 ≤ d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      have he0 : e 1 = 0 := Int.natAbs_eq_zero.mp hd0
      have h10 : (1 : NumberField.RingOfIntegers K) = 0 := e.injective (by simp [he0])
      exact one_ne_zero h10
    obtain ⟨s, hs⟩ : ∃ s : ℤ, e 1 = (d : ℤ) * s := by
      by_cases hnn : 0 ≤ e 1
      · exact ⟨1, by dsimp only [d]; rw [Int.natCast_natAbs, abs_of_nonneg hnn, mul_one]⟩
      · exact ⟨-1, by dsimp only [d]; rw [Int.natCast_natAbs, abs_of_neg (lt_of_not_ge hnn)]; ring⟩
    have hx : (d : ℤ) • e.symm s = (1 : NumberField.RingOfIntegers K) := by
      apply e.injective
      rw [map_zsmul, e.apply_symm_apply, smul_eq_mul, hs]
    exact one_primitive_in_ringOfIntegers K hd_pos hx
  have hS_top : ∀ S : Subring (NumberField.RingOfIntegers K), S = ⊤ := by
    intro S
    ext x
    simp only [Subring.mem_top, iff_true]
    have hsign : e 1 = 1 ∨ e 1 = -1 := Int.natAbs_eq_iff.mp he1_abs
    rcases hsign with hpos | hneg
    · have hx_eq : x = (e x) • (1 : NumberField.RingOfIntegers K) := by
        apply e.injective
        rw [map_zsmul, hpos, smul_eq_mul, mul_one]
      rw [hx_eq]
      exact S.toAddSubgroup.zsmul_mem S.one_mem (e x)
    · have hx_eq : x = (-(e x)) • (1 : NumberField.RingOfIntegers K) := by
        apply e.injective
        rw [map_zsmul, hneg, smul_eq_mul]
        ring
      rw [hx_eq]
      exact S.toAddSubgroup.zsmul_mem S.one_mem (-(e x))
  have hpr_ne1 : p ^ r ≠ 1 := by
    have : 2 ≤ p ^ r := by
      calc
        2 ≤ p := hp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ r := Nat.pow_le_pow_right hp.pos hr
    omega
  have hempty : {S : Subring (NumberField.RingOfIntegers K) | S.toAddSubgroup.index = p ^ r} = ∅ := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rw [hS_top S]
    change (⊤ : AddSubgroup (NumberField.RingOfIntegers K)).index ≠ p ^ r
    rw [AddSubgroup.index_top]
    exact hpr_ne1.symm
  dsimp only [subringCount]
  rw [hempty, Set.encard_empty]
  exact zero_le

/-- In any quadratic number field `K` (`Module.finrank ℚ K = 2`), `𝒪_K` has at most one unital
subring of any given index `m ≥ 1`. -/
lemma subringCount_finrank_two_le_one (K : Type*) [Field K] [NumberField K]
    (h2 : Module.finrank ℚ K = 2) {m : ℕ} (hm : 1 ≤ m) :
    subringCount (NumberField.RingOfIntegers K) m ≤ 1 := by
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers K)) = 2 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, NumberField.RingOfIntegers.rank K, h2]
  let b := (NumberField.RingOfIntegers.basis K).reindex (Fintype.equivFinOfCardEq hcard)
  let e : NumberField.RingOfIntegers K ≃+ ℤ × ℤ :=
    { toFun := fun x => (b.equivFun x 0, b.equivFun x 1)
      invFun := fun p => b.equivFun.symm ![p.1, p.2]
      left_inv := fun x => by
        dsimp only
        have hvec : ![b.equivFun x 0, b.equivFun x 1] = b.equivFun x := by
          ext i
          fin_cases i <;> rfl
        rw [hvec, LinearEquiv.symm_apply_apply]
      right_inv := fun ⟨x, y⟩ => by
        dsimp only
        rw [LinearEquiv.apply_symm_apply]
        rfl
      map_add' := fun x y => by simp }
  let a : ℤ := (e 1).1
  let c : ℤ := (e 1).2
  have hgcd : Int.gcd a c = 1 := by
    let d : ℕ := Int.gcd a c
    have hd_pos : 1 ≤ d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      have ha0 : a = 0 := by
        have : Int.gcd a c = 0 := hd0
        exact (Int.gcd_eq_zero_iff.mp this).1
      have hc0 : c = 0 := by
        have : Int.gcd a c = 0 := hd0
        exact (Int.gcd_eq_zero_iff.mp this).2
      have he0 : e 1 = 0 := Prod.ext ha0 hc0
      have h10 : (1 : NumberField.RingOfIntegers K) = 0 := e.injective (by simp [he0])
      exact one_ne_zero h10
    obtain ⟨a', ha'⟩ := Int.gcd_dvd_left (a := a) (b := c)
    obtain ⟨c', hc'⟩ := Int.gcd_dvd_right (a := a) (b := c)
    have hx : (d : ℤ) • e.symm (a', c') = (1 : NumberField.RingOfIntegers K) := by
      apply e.injective
      rw [map_zsmul, e.apply_symm_apply]
      ext
      · change (d : ℤ) * a' = a
        exact ha'.symm
      · change (d : ℤ) * c' = c
        exact hc'.symm
    exact one_primitive_in_ringOfIntegers K hd_pos hx
  let u : ℤ := Int.gcdA a c
  let w : ℤ := Int.gcdB a c
  have hbezout : u * a + w * c = 1 := by
    have h := Int.gcd_eq_gcd_ab a c
    rw [hgcd] at h
    push_cast at h
    dsimp only [u, w]
    linarith
  let ψ : (ℤ × ℤ) ≃+ (ℤ × ℤ) :=
    { toFun := fun p => (u * p.1 + w * p.2, -c * p.1 + a * p.2)
      invFun := fun q => (a * q.1 - w * q.2, c * q.1 + u * q.2)
      left_inv := fun ⟨x, y⟩ => by
        ext <;> dsimp only
        · calc a * (u * x + w * y) - w * (-c * x + a * y)
              = (u * a + w * c) * x := by ring
            _ = 1 * x := by rw [hbezout]
            _ = x := one_mul x
        · calc c * (u * x + w * y) + u * (-c * x + a * y)
              = (u * a + w * c) * y := by ring
            _ = 1 * y := by rw [hbezout]
            _ = y := one_mul y
      right_inv := fun ⟨x, y⟩ => by
        ext <;> dsimp only
        · calc u * (a * x - w * y) + w * (c * x + u * y)
              = (u * a + w * c) * x := by ring
            _ = 1 * x := by rw [hbezout]
            _ = x := one_mul x
        · calc -c * (a * x - w * y) + a * (c * x + u * y)
              = (u * a + w * c) * y := by ring
            _ = 1 * y := by rw [hbezout]
            _ = y := one_mul y
      map_add' := fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ => by
        ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring }
  let Φ : NumberField.RingOfIntegers K ≃+ ℤ × ℤ := e.trans ψ
  have hΦ1 : Φ 1 = (1, 0) := by
    ext
    · change u * a + w * c = 1
      exact hbezout
    · change -c * a + a * c = 0
      ring
  dsimp only [subringCount]
  rw [Set.encard_le_one_iff]
  intro S₁ S₂ hS₁ hS₂
  have hH_eq : ∀ S : Subring (NumberField.RingOfIntegers K), S.toAddSubgroup.index = m →
      S.toAddSubgroup.map Φ.toAddMonoidHom =
        (AddSubgroup.zmultiples (m : ℤ)).comap (AddMonoidHom.snd ℤ ℤ) := by
    intro S hS_idx
    let H : AddSubgroup (ℤ × ℤ) := S.toAddSubgroup.map Φ.toAddMonoidHom
    let J : AddSubgroup ℤ := H.map (AddMonoidHom.snd ℤ ℤ)
    have h10_mem : ((1 : ℤ), (0 : ℤ)) ∈ H := ⟨1, S.one_mem, hΦ1⟩
    have hx0_mem : ∀ x : ℤ, (x, (0 : ℤ)) ∈ H := by
      intro x
      have := H.zsmul_mem h10_mem x
      simpa using this
    have hH_comap : H = J.comap (AddMonoidHom.snd ℤ ℤ) := by
      ext ⟨x, y⟩
      constructor
      · intro hxy
        exact ⟨(x, y), hxy, rfl⟩
      · rintro ⟨⟨x₀, y₀⟩, hmem, hy⟩
        change y₀ = y at hy
        subst hy
        have hdiff : (x - x₀, (0 : ℤ)) ∈ H := hx0_mem (x - x₀)
        have hadd := H.add_mem hdiff hmem
        simpa using hadd
    have hH_idx : H.index = m := by
      rw [addSubgroup_index_map_equiv Φ S.toAddSubgroup]
      exact hS_idx
    have hJ_idx : J.index = m := by
      have hsurj : Function.Surjective (AddMonoidHom.snd ℤ ℤ) := fun y => ⟨(0, y), rfl⟩
      have hidx_eq := AddSubgroup.index_comap_of_surjective J hsurj
      rw [← hH_comap, hH_idx] at hidx_eq
      exact hidx_eq.symm
    change H = (AddSubgroup.zmultiples (m : ℤ)).comap (AddMonoidHom.snd ℤ ℤ)
    rw [hH_comap, int_addSubgroup_eq_zmultiples_of_index hm hJ_idx]
  have hmap_eq : S₁.toAddSubgroup.map Φ.toAddMonoidHom = S₂.toAddSubgroup.map Φ.toAddMonoidHom :=
    (hH_eq S₁ hS₁).trans (hH_eq S₂ hS₂).symm
  ext x
  constructor
  · intro hx
    have hmem : Φ x ∈ S₂.toAddSubgroup.map Φ.toAddMonoidHom := by
      rw [← hmap_eq]
      exact ⟨x, hx, rfl⟩
    rcases hmem with ⟨y, hy, hxy⟩
    have : y = x := Φ.injective hxy
    rwa [← this]
  · intro hx
    have hmem : Φ x ∈ S₁.toAddSubgroup.map Φ.toAddMonoidHom := by
      rw [hmap_eq]
      exact ⟨x, hx, rfl⟩
    rcases hmem with ⟨y, hy, hxy⟩
    have : y = x := Φ.injective hxy
    rwa [← this]

/-- For every `m ≥ 1`, `Fin 2 → ℤ` has an explicit congruence subring `{f | m ∣ f 0 - f 1}`
of index `m`, so `1 ≤ subringCount (Fin 2 → ℤ) m`. -/
lemma one_le_subringCount_fin2 {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ subringCount (Fin 2 → ℤ) m := by
  have : NeZero m := ⟨by omega⟩
  let S : Subring (Fin 2 → ℤ) :=
    { carrier := {f : Fin 2 → ℤ | (m : ℤ) ∣ f 0 - f 1}
      mul_mem' := fun {f g} hf hg => by
        obtain ⟨a, ha⟩ := hf
        obtain ⟨b, hb⟩ := hg
        refine ⟨a * g 0 + f 1 * b, ?_⟩
        change f 0 * g 0 - f 1 * g 1 = (m : ℤ) * (a * g 0 + f 1 * b)
        calc f 0 * g 0 - f 1 * g 1
            = (f 0 - f 1) * g 0 + f 1 * (g 0 - g 1) := by ring
          _ = (m : ℤ) * a * g 0 + f 1 * ((m : ℤ) * b) := by rw [ha, hb]
          _ = (m : ℤ) * (a * g 0 + f 1 * b) := by ring
      one_mem' := by simp
      add_mem' := fun {f g} hf hg => by
        obtain ⟨a, ha⟩ := hf
        obtain ⟨b, hb⟩ := hg
        refine ⟨a + b, ?_⟩
        change f 0 + g 0 - (f 1 + g 1) = (m : ℤ) * (a + b)
        linarith
      zero_mem' := by simp
      neg_mem' := fun {f} hf => by
        obtain ⟨a, ha⟩ := hf
        refine ⟨-a, ?_⟩
        change -f 0 - -f 1 = (m : ℤ) * -a
        linarith }
  let φ : (Fin 2 → ℤ) →+ ZMod m :=
    { toFun := fun f => ((f 0 - f 1 : ℤ) : ZMod m)
      map_zero' := by simp
      map_add' := fun f g => by
        simp only [Pi.add_apply]
        have : f 0 + g 0 - (f 1 + g 1) = (f 0 - f 1) + (g 0 - g 1) := by ring
        rw [this]
        push_cast
        rfl }
  have hker : φ.ker = S.toAddSubgroup := by
    ext f
    simp only [AddMonoidHom.mem_ker, φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    rfl
  have hsurj : Function.Surjective φ := by
    intro c
    refine ⟨![(c.val : ℤ), 0], ?_⟩
    simp [φ]
  have hequiv : ((Fin 2 → ℤ) ⧸ S.toAddSubgroup) ≃+ ZMod m := by
    rw [← hker]
    exact QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj
  have hS_idx : S.toAddSubgroup.index = m := by
    rw [AddSubgroup.index, Nat.card_congr hequiv.toEquiv, Nat.card_eq_fintype_card, ZMod.card]
  dsimp only [subringCount]
  exact Set.one_le_encard_iff_nonempty.mpr ⟨S, hS_idx⟩

/-- Every number field `K` in any universe is `ℚ`-algebra isomorphic to a number field in `Type 0`
(preserving `finrank`, `discr`, and `subringCount`). -/
lemma exists_type0_numberField_iso (K : Type*) [Field K] [NumberField K] :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L),
      Module.finrank ℚ L = Module.finrank ℚ K ∧
      NumberField.discr L = NumberField.discr K ∧
      ∀ m : ℕ, subringCount (NumberField.RingOfIntegers L) m =
        subringCount (NumberField.RingOfIntegers K) m := by
  have : Small.{0} K := small_of_injective (Module.finBasis ℚ K).equivFun.injective
  let e : Shrink.{0} K ≃ K := (equivShrink K).symm
  let : Field (Shrink.{0} K) := e.field
  let f : Shrink.{0} K ≃+* K :=
    { toEquiv := e
      map_mul' := fun x y => e.apply_symm_apply (e x * e y)
      map_add' := fun x y => e.apply_symm_apply (e x + e y) }
  have : CharZero (Shrink.{0} K) :=
    ⟨fun a b hab => Nat.cast_injective (R := K) (by
      have h := congrArg f hab
      simpa only [map_natCast] using h)⟩
  let fa : Shrink.{0} K ≃ₐ[ℚ] K :=
    AlgEquiv.ofRingEquiv (f := f) (fun q => by simp)
  have : Module.Finite ℚ (Shrink.{0} K) := Module.Finite.equiv fa.toLinearEquiv.symm
  have : NumberField (Shrink.{0} K) := {}
  refine ⟨Shrink.{0} K, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · exact fa.toLinearEquiv.finrank_eq
  · exact NumberField.discr_eq_discr_of_algEquiv (Shrink.{0} K) fa
  · intro m
    exact subringCount_eq_of_ringEquiv (NumberField.RingOfIntegers.mapAlgEquiv fa).toRingEquiv m

/-- Hypothesis `H1` (Provable Index-`p` Étale `𝔽_p`-Algebra Bound, `r = 1`, `n ≥ 3`):
at an unramified prime `p` in a number field of degree `n ≥ 3`, the number of orders of
index `p` in `𝒪_K` is at most the number of index-`p` subrings of `ℤ^n`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p : ℕ),
    3 ≤ Module.finrank ℚ K → p.Prime → ¬ ((p : ℤ) ∣ NumberField.discr K) →
      subringCount (NumberField.RingOfIntegers K) p ≤
        subringCount (Fin (Module.finrank ℚ K) → ℤ) p

/-- Hypothesis `H2` (Open Higher-Power Core, `r ≥ 2`, `n ≥ 3`):
at an unramified prime `p` in a number field of degree `n ≥ 3` and exponent `r ≥ 2`,
the number of orders of index `p ^ r` in `𝒪_K` is at most the number of index-`p ^ r`
subrings of `ℤ^n`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p r : ℕ),
    3 ≤ Module.finrank ℚ K → p.Prime → 2 ≤ r → ¬ ((p : ℤ) ∣ NumberField.discr K) →
      subringCount (NumberField.RingOfIntegers K) (p ^ r) ≤
        subringCount (Fin (Module.finrank ℚ K) → ℤ) (p ^ r)

/-- Forward direction: `OMA.S_mo_130089.main` (at `Type 0`) implies both `H1` and `H2`. -/
lemma reduction_mp (h : type_of% @OMA.S_mo_130089.main.{0}) : H1 ∧ H2 := by
  refine ⟨?_, ?_⟩
  · intro K _ _ p _ hp hndvd
    simpa [pow_one] using h K p 1 hp hndvd
  · intro K _ _ p r _ hp _ hndvd
    exact h K p r hp hndvd

/-- Main reduction theorem: the index-`p` bound `H1` and higher-power core `H2` together imply
`OMA.S_mo_130089.main` in every universe (with `r = 0`, `finrank = 1`, and `finrank = 2`
resolved unconditionally). -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_130089.main := by
  intro h1 h2 K _ _ p r hp hndvd
  by_cases hr0 : r = 0
  · subst hr0
    simp [subringCount_one]
  have hr1 : 1 ≤ r := by omega
  have hfin_pos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hdeg1 : Module.finrank ℚ K = 1
  · exact subringCount_finrank_one K hdeg1 hp hr1
  by_cases hdeg2 : Module.finrank ℚ K = 2
  · have hm : 1 ≤ p ^ r := Nat.one_le_pow r p hp.pos
    have hle1 : subringCount (NumberField.RingOfIntegers K) (p ^ r) ≤ 1 :=
      subringCount_finrank_two_le_one K hdeg2 hm
    have h1le : 1 ≤ subringCount (Fin (Module.finrank ℚ K) → ℤ) (p ^ r) := by
      rw [hdeg2]
      exact one_le_subringCount_fin2 hm
    exact le_trans hle1 h1le
  have hdeg3 : 3 ≤ Module.finrank ℚ K := by omega
  obtain ⟨L, _, _, hfinL, hdiscrL, hcntL⟩ := exists_type0_numberField_iso K
  rw [← hcntL (p ^ r), ← hfinL]
  have hdeg3L : 3 ≤ Module.finrank ℚ L := by omega
  have hndvdL : ¬ ((p : ℤ) ∣ NumberField.discr L) := by rwa [hdiscrL]
  by_cases hr_eq1 : r = 1
  · subst hr_eq1
    simpa [pow_one] using h1 L p hdeg3L hp hndvdL
  · exact h2 L p r hdeg3L hp (by omega) hndvdL

end OMA.R_mo_130089_R1
