import OMAStatements.S_mo_41645

/-!
# Proof of MathOverflow 41645

Let `R` be a (possibly noncommutative) Noetherian domain and `S : Subring R`.
Note that in any domain, `a * b = 1` implies `b * a = 1` because `a * (b * a - 1) = 0`.

1. For nonzero elements, `FactorsUniquely S x` holds for all `x ≠ 0` iff units reflect from
   `R` to `S` and `CoversIntersections S` holds:
   * `(→)` Unit reflection follows from applying `LeftPrimitive S y₀` (from `1 = s₀ * y₀`) to
     `s * (r * y₀) = y₀` when `s * r = 1`. `CoversIntersections S` follows by factoring `x = u * y`
     and `a = s' * y'` when `x = s * a = t * b`, then applying uniqueness to `(s * s', y')` and
     `(u, y)`.
   * `(←)` Existence uses the ascending chain condition on left ideals `{Ideal.span {y} | ∃ s : S,
     (s : R) * y = x}` (if `t * z = y` for a nonunit `t : S`, maximality yields `z = r * y`,
     forcing `t * r = 1`, contradiction). Uniqueness uses `CoversIntersections S` on `(s, t, x)`
     to find `u = s * a = t * b` dividing `x`, forcing `a, b ∈ Sˣ` by left primitivity.
2. Under the literal reading including `x = 0`, `∀ x, FactorsUniquely S x` holds iff `S = ⊤`:
   comparing `0 = (0 : S) * 1` and `0 = (0 : S) * y` forces every left-primitive `y` to be
   a unit in `S` (hence in `S`), so factoring arbitrary `r = s * y` puts `r ∈ S`.
-/

namespace OMA.S_mo_41645_proof

open OMA.S_mo_41645

private lemma mul_comm_one_of_isDomain {R : Type*} [Ring R] [IsDomain R]
    {a b : R} (h : a * b = 1) : b * a = 1 := by
  have ha : a ≠ 0 := fun ha0 => by simp [ha0] at h
  have hmul : a * (b * a - 1) = 0 := by
    rw [mul_sub, ← mul_assoc, h, one_mul, mul_one, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ha)

private lemma isUnit_of_mul_eq_one {R : Type*} [Ring R] [IsDomain R]
    {a b : R} (h : a * b = 1) : IsUnit a :=
  ⟨⟨a, b, h, mul_comm_one_of_isDomain h⟩, rfl⟩

private lemma unit_reflect_of_factors_one {R : Type*} [Ring R] [IsDomain R]
    {S : Subring R} (h1 : FactorsUniquely S (1 : R)) :
    ∀ s : S, IsUnit (s : R) → IsUnit s := by
  intro s hsR
  obtain ⟨r, hr⟩ := hsR.exists_right_inv
  obtain ⟨⟨_, y₀, _, hy₀⟩, _⟩ := h1
  have hy : (s : R) * (r * y₀) = y₀ := by
    rw [← mul_assoc, hr, one_mul]
  exact hy₀ s (r * y₀) hy

private lemma leftPrimitive_one {R : Type*} [Ring R] [IsDomain R]
    {S : Subring R} (hunit : ∀ s : S, IsUnit (s : R) → IsUnit s) :
    LeftPrimitive S (1 : R) := by
  intro s y hsy
  exact hunit s (isUnit_of_mul_eq_one hsy)

private lemma leftPrimitive_top_iff {R : Type*} [Ring R] [IsDomain R] (y : R) :
    LeftPrimitive (⊤ : Subring R) y ↔ IsUnit y := by
  constructor
  · intro hy
    have h := hy ⟨y, trivial⟩ 1 (mul_one y)
    rcases h with ⟨u, hu⟩
    have huR : ((u : (⊤ : Subring R)) : R) = y := congrArg Subtype.val hu
    rw [← huR]
    exact ⟨⟨(u : (⊤ : Subring R)), (u⁻¹ : (⊤ : Subring R)ˣ),
      by exact_mod_cast u.mul_inv, by exact_mod_cast u.inv_mul⟩, rfl⟩
  · intro hy s z hsz
    have hyinv := hy.exists_right_inv
    obtain ⟨w, hw⟩ := hyinv
    have hsw : (s : R) * (z * w) = 1 := by rw [← mul_assoc, hsz, hw]
    have hws : (z * w) * (s : R) = 1 := mul_comm_one_of_isDomain hsw
    exact ⟨⟨s, ⟨z * w, trivial⟩, Subtype.ext hsw, Subtype.ext hws⟩, rfl⟩

private lemma exists_leftPrimitive_factor {R : Type*} [Ring R] [IsDomain R] [IsNoetherianRing R]
    (S : Subring R) (hunit : ∀ s : S, IsUnit (s : R) → IsUnit s) {x : R} (hx : x ≠ 0) :
    ∃ (s : S) (y : R), (s : R) * y = x ∧ LeftPrimitive S y := by
  let T : Set (Ideal R) := {I | ∃ (s : S) (y : R), (s : R) * y = x ∧ I = Ideal.span {y}}
  have hT_ne : T.Nonempty := ⟨Ideal.span {x}, 1, x, one_mul x, rfl⟩
  have hwf : WellFounded ((· > ·) : Ideal R → Ideal R → Prop) := wellFounded_gt
  obtain ⟨I₀, ⟨s, y, hsy, rfl⟩, hmax⟩ := hwf.has_min T hT_ne
  refine ⟨s, y, hsy, fun t z htz => ?_⟩
  have hy_mem : y ∈ Ideal.span ({z} : Set R) := by
    rw [← htz]
    exact Ideal.mul_mem_left _ (t : R) (Ideal.subset_span (Set.mem_singleton z))
  have hle : Ideal.span ({y} : Set R) ≤ Ideal.span ({z} : Set R) :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hy_mem)
  have hmem_z : Ideal.span ({z} : Set R) ∈ T :=
    ⟨s * t, z, by rw [Subring.coe_mul, mul_assoc, htz, hsy], rfl⟩
  have heq : Ideal.span ({y} : Set R) = Ideal.span ({z} : Set R) := by
    by_contra hne
    exact hmax _ hmem_z (lt_of_le_of_ne hle hne)
  have hz_mem : z ∈ Ideal.span ({y} : Set R) := by
    rw [heq]
    exact Ideal.subset_span (Set.mem_singleton z)
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hz_mem
  have hr' : r * y = z := hr
  have hy_eq : ((t : R) * r) * y = 1 * y := by
    rw [mul_assoc, hr', htz, one_mul]
  have hy0 : y ≠ 0 := by
    intro hyz
    rw [hyz, mul_zero] at hsy
    exact hx hsy.symm
  have htr : (t : R) * r = 1 := mul_right_cancel₀ hy0 hy_eq
  exact hunit t (isUnit_of_mul_eq_one htr)

private lemma main_proof : type_of% @OMA.S_mo_41645.main := by
  intro R _ _ _ S _
  constructor
  · constructor
    · intro hfac
      have hunit : ∀ s : S, IsUnit (s : R) → IsUnit s :=
        unit_reflect_of_factors_one (hfac 1 one_ne_zero)
      refine ⟨hunit, fun s t x hx hsx htx => ?_⟩
      obtain ⟨a, hsa⟩ := hsx
      have ha0 : a ≠ 0 := fun ha => by simp [ha] at hsa; exact hx hsa
      obtain ⟨⟨u, y, huy, hy⟩, huniq⟩ := hfac x hx
      obtain ⟨⟨s', y', hs'y', hy'⟩, _⟩ := hfac a ha0
      have hss' : ((s * s' : S) : R) * y' = x := by
        rw [Subring.coe_mul, mul_assoc, hs'y', ← hsa]
      obtain ⟨w, hwu, _⟩ := huniq (s * s') u y' y hss' huy hy' hy
      refine ⟨u, ?_, ?_, y, huy.symm⟩
      · exact ⟨s' * (w : S), by rw [hwu, mul_assoc]⟩
      · obtain ⟨b, htb⟩ := htx
        have hb0 : b ≠ 0 := fun hb => by simp [hb] at htb; exact hx htb
        obtain ⟨⟨t', z', ht'z', hz'⟩, _⟩ := hfac b hb0
        have htt' : ((t * t' : S) : R) * z' = x := by
          rw [Subring.coe_mul, mul_assoc, ht'z', ← htb]
        obtain ⟨w', hw'u, _⟩ := huniq (t * t') u z' y htt' huy hz' hy
        exact ⟨t' * (w' : S), by rw [hw'u, mul_assoc]⟩
    · rintro ⟨hunit, hcov⟩ x hx
      refine ⟨exists_leftPrimitive_factor S hunit hx, fun s t y z hsy htz hy hz => ?_⟩
      obtain ⟨u, ⟨a, rfl⟩, ⟨b, hub⟩, w, hxw⟩ :=
        hcov s t x hx ⟨y, hsy.symm⟩ ⟨z, htz.symm⟩
      have hs0 : (s : R) ≠ 0 := fun hs => by simp [hs] at hsy; exact hx hsy.symm
      have ht0 : (t : R) ≠ 0 := fun ht => by simp [ht] at htz; exact hx htz.symm
      have hy_eq : (a : R) * w = y := by
        apply mul_left_cancel₀ hs0
        rw [← mul_assoc, ← Subring.coe_mul, ← hxw, hsy]
      have hz_eq : (b : R) * w = z := by
        apply mul_left_cancel₀ ht0
        rw [← mul_assoc, ← Subring.coe_mul, ← hub, ← hxw, htz]
      rcases hy a w hy_eq with ⟨ua, rfl⟩
      rcases hz b w hz_eq with ⟨ub, rfl⟩
      let v : Sˣ := ua * ub⁻¹
      refine ⟨v, ?_, ?_⟩
      · have hv_eq : s * (v : S) = s * (ua : S) * (ub⁻¹ : Sˣ) := by
          simp [v, mul_assoc]
        rw [hv_eq, hub, mul_assoc, Units.mul_inv, mul_one]
      · have hbz : ((ub⁻¹ : Sˣ) : R) * z = w := by
          rw [← hz_eq, ← mul_assoc]
          have hinv : ((ub⁻¹ : Sˣ) : R) * ((ub : S) : R) = 1 := by
            exact_mod_cast ub.inv_mul
          rw [hinv, one_mul]
        rw [← hy_eq, ← hbz, ← mul_assoc]
        simp [v]
  · constructor
    · intro hfac
      have hunit : ∀ s : S, IsUnit (s : R) → IsUnit s :=
        unit_reflect_of_factors_one (hfac 1)
      have h1_prim : LeftPrimitive S (1 : R) := leftPrimitive_one hunit
      have hprim_mem : ∀ y : R, LeftPrimitive S y → y ∈ S := by
        intro y hy
        obtain ⟨_, huniq0⟩ := hfac 0
        obtain ⟨u, _, hu1⟩ := huniq0 0 0 1 y (zero_mul 1) (zero_mul y) h1_prim hy
        have hy_eq : y = ((u⁻¹ : Sˣ) : S) := by
          calc y = 1 * y := (one_mul y).symm
            _ = (((u⁻¹ : Sˣ) : S) : R) * (((u : Sˣ) : S) : R) * y := by
                  have h : (((u⁻¹ : Sˣ) : S) : R) * (((u : Sˣ) : S) : R) = 1 := by
                    exact_mod_cast u.inv_mul
                  rw [h]
            _ = (((u⁻¹ : Sˣ) : S) : R) * ((((u : Sˣ) : S) : R) * y) := mul_assoc _ _ _
            _ = (((u⁻¹ : Sˣ) : S) : R) * 1 := by rw [← hu1]
            _ = (((u⁻¹ : Sˣ) : S) : R) := mul_one _
        rw [hy_eq]
        exact ((u⁻¹ : Sˣ) : S).2
      rw [eq_top_iff]
      intro r _
      obtain ⟨⟨s, y, hsy, hy⟩, _⟩ := hfac r
      rw [← hsy]
      exact S.mul_mem s.2 (hprim_mem y hy)
    · intro htop x
      subst htop
      by_cases hx : x = 0
      · subst hx
        refine ⟨⟨0, 1, zero_mul 1, (leftPrimitive_top_iff 1).mpr isUnit_one⟩, ?_⟩
        intro s t y z hsy htz hy hz
        rcases (leftPrimitive_top_iff y).mp hy with ⟨uy, rfl⟩
        rcases (leftPrimitive_top_iff z).mp hz with ⟨uz, rfl⟩
        have hs0 : s = 0 := Subtype.ext ((mul_eq_zero.mp hsy).resolve_right uy.ne_zero)
        have ht0 : t = 0 := Subtype.ext ((mul_eq_zero.mp htz).resolve_right uz.ne_zero)
        let uR : Rˣ := uy * uz⁻¹
        let u : (⊤ : Subring R)ˣ :=
          ⟨⟨uR, trivial⟩, ⟨(uR⁻¹ : Rˣ), trivial⟩,
            Subtype.ext uR.mul_inv, Subtype.ext uR.inv_mul⟩
        refine ⟨u, by rw [hs0, ht0, zero_mul], ?_⟩
        change (uy : R) = (uR : R) * (uz : R)
        simp [uR, mul_assoc]
      · have h1_prim : LeftPrimitive (⊤ : Subring R) (1 : R) :=
          (leftPrimitive_top_iff 1).mpr isUnit_one
        refine ⟨⟨⟨x, trivial⟩, 1, mul_one x, h1_prim⟩, ?_⟩
        intro s t y z hsy htz hy hz
        rcases (leftPrimitive_top_iff y).mp hy with ⟨uy, rfl⟩
        rcases (leftPrimitive_top_iff z).mp hz with ⟨uz, rfl⟩
        let uR : Rˣ := uy * uz⁻¹
        let u : (⊤ : Subring R)ˣ :=
          ⟨⟨uR, trivial⟩, ⟨(uR⁻¹ : Rˣ), trivial⟩,
            Subtype.ext uR.mul_inv, Subtype.ext uR.inv_mul⟩
        refine ⟨u, ?_, ?_⟩
        · apply Subtype.ext
          change (t : R) = (s : R) * (uR : R)
          have hu_z : (uR : R) * (uz : R) = (uy : R) := by simp [uR, mul_assoc]
          apply mul_right_cancel₀ uz.ne_zero
          rw [htz, mul_assoc, hu_z, hsy]
        · change (uy : R) = (uR : R) * (uz : R)
          simp [uR, mul_assoc]

end OMA.S_mo_41645_proof

open OMA.S_mo_41645_proof in
theorem OMA.solution : type_of% @OMA.S_mo_41645.main := main_proof
