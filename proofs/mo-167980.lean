import OMAStatements.S_mo_167980

namespace AuxBlock
noncomputable section
set_option maxHeartbeats 2000000 in

abbrev Poly := MvPolynomial ℕ ℚ
abbrev KK := Localization (nonZeroDivisors Poly)

/-- Variable shift `X i ↦ X (i+1)`, as a ring hom. -/
noncomputable def sh : Poly →+* Poly :=
  (MvPolynomial.rename (fun i => i + 1) : Poly →ₐ[ℚ] Poly).toRingHom

lemma apply_sh (p : Poly) : sh p = MvPolynomial.rename (fun i => i + 1) p := rfl
lemma sh_inj : Function.Injective sh := MvPolynomial.rename_injective _ (fun i j h => by simpa using h)
lemma sh_zero : sh 0 = 0 := map_zero sh
lemma sh_one : sh 1 = 1 := map_one sh
lemma sh_nz (p : Poly) (h : sh p = 0) : p = 0 := sh_inj (h.trans sh_zero.symm)

lemma alpha_hy : nonZeroDivisors Poly ≤ Submonoid.comap sh (nonZeroDivisors Poly) := by
  intro x hx
  exact mem_nonZeroDivisors_iff_ne_zero.mpr
    (fun h0 : sh x = 0 => mem_nonZeroDivisors_iff_ne_zero.mp hx (sh_inj (h0.trans sh_zero.symm)))

/-- The shift endomorphism of the fraction field; its image is the subfield
ℚ(X i : i ≥ 1). -/
noncomputable def alpha : KK →+* KK :=
  IsLocalization.map KK sh alpha_hy

lemma alpha_mul (x y : KK) : alpha (x * y) = alpha x * alpha y := map_mul alpha x y
lemma alpha_zero : alpha 0 = 0 := map_zero alpha
lemma alpha_one : alpha 1 = 1 := map_one alpha

lemma alpha_inj : Function.Injective alpha := by
  rw [show alpha = IsLocalization.map KK sh alpha_hy from rfl]
  exact IsLocalization.map_injective_of_injective' (M := nonZeroDivisors Poly) (S := Poly)
    (Sₘ := KK) alpha_hy
    (fun hmem => mem_nonZeroDivisors_iff_ne_zero.mp hmem rfl)
    sh_inj

lemma alpha_nz {z : KK} (hh : alpha z = 0) : z = 0 := by
  rw [← map_zero alpha] at hh
  exact alpha_inj hh

lemma alamap_ne_zero {d : Poly} (hd : d ∈ nonZeroDivisors Poly) :
    (algebraMap Poly KK d) ≠ 0 := by
  intro h0
  have hu : IsUnit ((algebraMap Poly KK d)) := IsLocalization.map_units KK ⟨d, hd⟩
  rw [h0] at hu
  exact hu.ne_zero rfl

/-- Every nonzero element of the fraction field has a two-sided inverse. -/
lemma inv_ex (z : KK) (hz : z ≠ 0) : ∃ c : KK, c * z = 1 := by
  obtain ⟨⟨r, d⟩, hsurj⟩ := IsLocalization.surj (nonZeroDivisors Poly) z
  simp at hsurj
  have hd0 : (algebraMap Poly KK (↑d)) ≠ 0 := alamap_ne_zero d.2
  have hr0 : r ≠ 0 := by
    intro h00
    apply hz
    rw [h00, map_zero] at hsurj
    exact (mul_eq_zero.mp hsurj).resolve_right hd0
  have hr : r ∈ nonZeroDivisors Poly := mem_nonZeroDivisors_iff_ne_zero.mpr hr0
  refine ⟨IsLocalization.mk' KK (↑d) ⟨r, hr⟩, ?_⟩
  have key : IsLocalization.mk' KK (↑d) ⟨r, hr⟩ * z * algebraMap Poly KK (↑d)
      = algebraMap Poly KK (↑d) := by
    rw [mul_assoc, hsurj, IsLocalization.mk'_spec]
  exact mul_right_cancel₀ hd0 (key.trans (one_mul _).symm)

/-- X 0 ↦ 0, other variables fixed. -/
noncomputable def kill : Poly →+* Poly :=
  MvPolynomial.eval₂Hom (MvPolynomial.C) (fun i => if i = 0 then 0 else MvPolynomial.X i)

lemma kill_X (i : ℕ) : kill (MvPolynomial.X i) = if i = 0 then 0 else MvPolynomial.X i :=
  MvPolynomial.eval₂Hom_X' _ _ i

lemma kill_sh_eq : kill.comp sh = sh := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · rw [RingHom.comp_apply, apply_sh, MvPolynomial.rename_C]
    show (MvPolynomial.eval₂Hom (MvPolynomial.C)
      (fun i => if i = 0 then 0 else MvPolynomial.X i)) (MvPolynomial.C r) = MvPolynomial.C r
    rw [MvPolynomial.eval₂Hom_C]
  · rw [RingHom.comp_apply, apply_sh, MvPolynomial.rename_X, kill_X, if_neg (by omega)]

lemma kill_sh (p : Poly) : kill (sh p) = sh p := DFunLike.congr_fun kill_sh_eq p

lemma X0_ne : (MvPolynomial.X (0:ℕ) : Poly) ≠ 0 := MvPolynomial.X_ne_zero 0

/-- Sum telescoping at the bottom. -/
lemma sum_bottom_split (k : ℕ) (f : ℕ → Poly) :
    (∑ i ∈ Finset.range (k+1), f i) = f 0 + ∑ i ∈ Finset.range k, f (i+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

/-- Independence peel: Σ sh(N j) · X0^j = 0 forces every N j = 0. -/
lemma peel (J : ℕ) (N : ℕ → Poly) :
    (∑ j ∈ Finset.range (J+1), sh (N j) * (MvPolynomial.X (0:ℕ) ^ j)) = 0 →
    ∀ j ≤ J, N j = 0 := by
  have hkillX : kill (MvPolynomial.X (0:ℕ)) = 0 := by simp [kill_X]
  intro h
  induction J generalizing N with
  | zero =>
    intro j hj
    have hj0 : j = 0 := Nat.le_zero.mp hj
    subst hj0
    exact sh_inj ((by simpa using h : sh (N 0) = 0).trans sh_zero.symm)
  | succ J ih =>
    have hks0 : kill (∑ j ∈ Finset.range (J+2), sh (N j) * (MvPolynomial.X (0:ℕ) ^ j)) = 0 :=
      congrArg kill h
    rw [map_sum] at hks0
    have h1 : (∑ j ∈ Finset.range (J+2), sh (N j) * (0:Poly) ^ j)
        = (∑ j ∈ Finset.range (J+2), kill (sh (N j) * (MvPolynomial.X (0:ℕ) ^ j))) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [map_mul, map_pow, hkillX, kill_sh]
    have h1f := h1.trans hks0
    rw [sum_bottom_split, pow_zero] at h1f
    have hrest1 : (∑ j ∈ Finset.range (J+1), sh (N (j+1)) * (0:Poly) ^ (j+1)) = 0 := by
      refine Finset.sum_eq_zero (fun i _ => ?_)
      have : (0:Poly) ^ (i+1) = 0 := zero_pow (by omega)
      rw [this, mul_zero]
    rw [hrest1] at h1f
    have hzero : sh (N 0) = 0 := by simpa using h1f
    have hN0 : N 0 = 0 := sh_inj (hzero.trans sh_zero.symm)
    -- divide by X 0 and reindex
    have hsplit2 : (∑ j ∈ Finset.range (J+2), sh (N j) * (MvPolynomial.X (0:ℕ) ^ j))
        = sh (N 0) * (MvPolynomial.X (0:ℕ) ^ 0)
          + ∑ j ∈ Finset.range (J+1), sh (N (j+1)) * (MvPolynomial.X (0:ℕ) ^ (j+1)) :=
      sum_bottom_split _ _
    have hrest : (∑ j ∈ Finset.range (J+1), sh (N (j+1)) * (MvPolynomial.X (0:ℕ) ^ (j+1))) = 0 := by
      have hh := h
      rw [hsplit2, hN0, sh_zero] at hh
      rw [zero_mul, zero_add] at hh
      exact hh
    have hstep : (∑ j ∈ Finset.range (J+1), sh (N (j+1)) * (MvPolynomial.X (0:ℕ) ^ j)) = 0 := by
      have heq' : ∀ j ∈ Finset.range (J+1),
          (MvPolynomial.X (0:ℕ)) * (sh (N (j+1)) * (MvPolynomial.X (0:ℕ) ^ j))
          = sh (N (j+1)) * (MvPolynomial.X (0:ℕ) ^ (j+1)) := fun j _ => by
        rw [mul_comm, mul_assoc, ← pow_succ]
      have heq : (MvPolynomial.X (0:ℕ)) * (∑ j ∈ Finset.range (J+1), sh (N (j+1)) * (MvPolynomial.X (0:ℕ) ^ j)) = 0 := by
        rw [Finset.mul_sum]
        rw [Finset.sum_congr rfl heq']
        exact hrest
      rcases mul_eq_zero.mp heq with hz | hz
      · exact absurd hz X0_ne
      · exact hz
    have hrec := ih (fun k => N (k+1)) hstep
    intro j hj
    rcases Nat.eq_zero_or_pos j with hz | hp
    · exact hz ▸ hN0
    · have hjle : j - 1 ≤ J := by omega
      have hrec' := hrec (j - 1) hjle
      have hj1 : j - 1 + 1 = j := by omega
      rw [hj1] at hrec'
      exact hrec'
open OMA.S_mo_167980

/-! ### The matrix witness ring -/

set_option maxHeartbeats 2000000 in
abbrev M2 := Matrix (Fin 2) (Fin 2) KK

set_option maxHeartbeats 2000000 in
def thm (u v : KK) : M2 := Matrix.of ![![u, v], ![0, alpha u]]

set_option maxHeartbeats 2000000 in
lemma thm_00 (u v : KK) : thm u v 0 0 = u := rfl
lemma thm_01 (u v : KK) : thm u v 0 1 = v := rfl
lemma thm_10 (u v : KK) : thm u v 1 0 = 0 := rfl
lemma thm_11 (u v : KK) : thm u v 1 1 = alpha u := rfl

set_option maxHeartbeats 2000000 in
lemma thm_10_ne (u v : KK) (hh : thm u v = 0) : v = 0 := by
  have h1 := thm_01 u v
  rw [hh] at h1
  exact h1.symm

set_option maxHeartbeats 2000000 in
lemma thm_one' : thm (1:KK) 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [thm, alpha_one, Matrix.one_apply]

set_option maxHeartbeats 2000000 in
lemma thm_zero : thm (0:KK) 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [thm, alpha_zero, Matrix.zero_apply]

set_option maxHeartbeats 2000000 in
lemma thm_add (u v u' v' : KK) : thm u v + thm u' v' = thm (u + u') (v + v') := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [thm, Matrix.add_apply]

set_option maxHeartbeats 2000000 in
lemma thm_neg (u v : KK) : -thm u v = thm (-u) (-v) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [thm, Matrix.neg_apply, map_neg]

set_option maxHeartbeats 2000000 in
lemma thm_mul (u v u' v' : KK) :
    thm u v * thm u' v' = thm (u * u') (u * v' + v * alpha u') := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [thm, Matrix.mul_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, alpha_mul, alpha_one, alpha_zero]

set_option maxHeartbeats 2000000 in
def Sm : Subring M2 where
  carrier := Set.range (fun (p : KK × KK) => thm p.1 p.2)
  one_mem' := ⟨(1, 0), thm_one'⟩
  mul_mem' := by
    intro a b ha hb
    obtain ⟨p, hp⟩ := Set.mem_range.mp ha
    obtain ⟨p', hp'⟩ := Set.mem_range.mp hb
    exact Set.mem_range.mpr
      ⟨(p.1 * p'.1, p.1 * p'.2 + p.2 * alpha p'.1), by rw [← hp, ← hp', thm_mul]⟩
  zero_mem' := ⟨(0, 0), thm_zero⟩
  add_mem' := by
    intro a b ha hb
    obtain ⟨p, hp⟩ := Set.mem_range.mp ha
    obtain ⟨p', hp'⟩ := Set.mem_range.mp hb
    exact Set.mem_range.mpr
      ⟨(p.1 + p'.1, p.2 + p'.2), by rw [← hp, ← hp', thm_add]⟩
  neg_mem' := by
    intro a ha
    obtain ⟨p, hp⟩ := Set.mem_range.mp ha
    exact Set.mem_range.mpr ⟨(-p.1, -p.2), by rw [← hp, thm_neg]⟩

set_option maxHeartbeats 2000000 in
lemma Sm_mem (M : M2) : M ∈ Sm ↔ ∃ u v, M = thm u v := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p.1, p.2, hp.symm⟩
  · rintro ⟨u, v, rfl⟩
    exact ⟨(u, v), rfl⟩

/-! ### The left socle -/

set_option maxHeartbeats 2000000 in
lemma coe_mul (a b : ↥Sm) : ((a * b : ↥Sm) : M2) = (a : M2) * (b : M2) := rfl

set_option maxHeartbeats 2000000 in
lemma coe_smul (a b : ↥Sm) : ((a • b : ↥Sm) : M2) = (a : M2) * (b : M2) := rfl

set_option maxHeartbeats 2000000 in
lemma coe_zero : (((0 : ↥Sm) : M2)) = 0 := rfl

set_option maxHeartbeats 2000000 in
lemma sub_le_mem {P Q : Submodule ↥Sm ↥Sm} {x : ↥Sm} (h : P ≤ Q) (hx : x ∈ P) : x ∈ Q :=
  SetLike.le_def.mp h hx

set_option maxHeartbeats 2000000 in
lemma Sm_coe_mk (M : M2) (hM : M ∈ Sm) : ((⟨M, hM⟩ : ↥Sm) : M2) = M := rfl

set_option maxHeartbeats 2000000 in
lemma thm_eq_of_eq_eq (a b c d : KK) (h1 : a = c) (h2 : b = d) : thm a b = thm c d := by
  subst h1
  subst h2
  rfl

set_option maxHeartbeats 2000000 in
/-- Membership in a bottom submodule forces the element to vanish. -/
lemma eq_zero_of_mem_bot {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {P : Submodule R M} (hP : P = ⊥) {x : M} (hx : x ∈ P) : x = 0 :=
  (Submodule.eq_bot_iff P).mp hP x hx

set_option maxHeartbeats 2000000 in
lemma bot_le_exists {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (P : Submodule R M) (hP : P ≠ ⊥) : ∃ x : M, x ∈ P ∧ x ≠ 0 := by
  by_contra hh
  refine hP ((Submodule.eq_bot_iff P).mpr fun x hx => ?_)
  by_contra hyn
  exact (hh ⟨x, hx, hyn⟩).elim

set_option maxHeartbeats 2000000 in
def sgen : ↥Sm := ⟨thm 0 1, (Sm_mem (thm 0 1)).mpr ⟨0, 1, rfl⟩⟩

set_option maxHeartbeats 2000000 in
lemma sgen_val : (sgen : ↥Sm).val = thm 0 1 := rfl

set_option maxHeartbeats 2000000 in
abbrev VL : Submodule ↥Sm ↥Sm := Submodule.span ↥Sm {sgen}

set_option maxHeartbeats 2000000 in
lemma VL_carrier (x : ↥Sm) : x ∈ VL ↔ ∃ z : KK, (x : M2) = thm 0 z := by
  constructor
  · intro hx
    rw [Submodule.mem_span_singleton] at hx
    obtain ⟨y, hy⟩ := hx
    obtain ⟨u, v, hyv⟩ := (Sm_mem (y : M2)).mp y.property
    refine ⟨u, ?_⟩
    rw [← hy, coe_smul, sgen_val, hyv, thm_mul]
    exact thm_eq_of_eq_eq _ _ _ _ (by simp) (by simp [alpha_zero, mul_one, zero_mul, add_zero])
  · rintro ⟨z, hx⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨⟨thm z 0, (Sm_mem (thm z 0)).mpr ⟨z, 0, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    rw [hx, coe_smul, Sm_coe_mk _ _, sgen_val, thm_mul]
    exact thm_eq_of_eq_eq _ _ _ _ (by simp) (by simp [alpha_zero, mul_one, zero_mul, add_zero])

set_option maxHeartbeats 2000000 in
lemma sgen_ne_zero : (sgen : ↥Sm) ≠ 0 := by
  intro h
  have hh : ((sgen : ↥Sm) : M2) 0 1 = (1 : KK) := thm_01 (0 : KK) (1 : KK)
  rw [h, coe_zero] at hh
  rw [Matrix.zero_apply] at hh
  exact one_ne_zero hh.symm

set_option maxHeartbeats 2000000 in
lemma VL_ne_bot : VL ≠ ⊥ := by
  have hs : sgen ∈ VL := Submodule.mem_span_singleton_self sgen
  intro h
  exact sgen_ne_zero (eq_zero_of_mem_bot h hs)

set_option maxHeartbeats 2000000 in
lemma VL_isAtom : IsAtom (VL : Submodule ↥Sm ↥Sm) := by
  refine ⟨VL_ne_bot, fun J hJ => ?_⟩
  by_contra hJ0
  obtain ⟨x, hxJ, hx0⟩ := bot_le_exists J hJ0
  have hxVL : x ∈ VL := sub_le_mem (le_of_lt hJ) hxJ
  obtain ⟨z, hxz⟩ := (VL_carrier x).mp hxVL
  have hz0 : z ≠ 0 := by
    intro h0
    apply hx0
    apply Subtype.ext
    rw [hxz, h0, thm_zero, coe_zero]
  obtain ⟨c, hc⟩ := inv_ex z hz0
  have hsgen : sgen = (⟨thm c 0, (Sm_mem (thm c 0)).mpr ⟨c, 0, rfl⟩⟩ : ↥Sm) • x := Subtype.ext (by
    rw [coe_smul, sgen_val, Sm_coe_mk _ _, hxz, thm_mul]
    exact thm_eq_of_eq_eq _ _ _ _ (by simp) (by simp [hc, add_zero]))
  have hVLle : VL ≤ J := Submodule.span_le.mpr fun y hy => by
    simp only [Set.mem_singleton_iff] at hy
    rw [hy, hsgen]
    exact Submodule.smul_mem J ⟨thm c 0, (Sm_mem (thm c 0)).mpr ⟨c, 0, rfl⟩⟩ hxJ
  exact ne_of_lt hJ (le_antisymm (le_of_lt hJ) hVLle)

set_option maxHeartbeats 2000000 in
lemma VL_le_of_elem (I : Submodule ↥Sm ↥Sm) (x : ↥Sm) (hxI : x ∈ I) (hx0 : x ≠ 0) : VL ≤ I := by
  obtain ⟨u, v, hxv⟩ := (Sm_mem (x : M2)).mp x.property
  rcases eq_or_ne u 0 with hu | hu
  · have hvne : v ≠ 0 := by
      intro h0
      apply hx0
      apply Subtype.ext
      rw [hxv, hu, h0, thm_zero, coe_zero]
    obtain ⟨c, hc⟩ := inv_ex v hvne
    have heq : sgen = (⟨thm c 0, (Sm_mem (thm c 0)).mpr ⟨c, 0, rfl⟩⟩ : ↥Sm) • x := Subtype.ext (by
      rw [coe_smul, sgen_val, Sm_coe_mk _ _, hxv, thm_mul, hu, hc]
      exact thm_eq_of_eq_eq _ _ _ _ (by simp) (by simp [add_zero, zero_mul]))
    refine Submodule.span_le.mpr ?_
    intro y hy
    simp only [Set.mem_singleton_iff] at hy
    rw [hy, heq]
    exact Submodule.smul_mem I ⟨thm c 0, (Sm_mem (thm c 0)).mpr ⟨c, 0, rfl⟩⟩ hxI
  · obtain ⟨c, hc⟩ := inv_ex (alpha u) (fun hh => hu (alpha_nz hh))
    have heq : sgen = (⟨thm 0 c, (Sm_mem (thm 0 c)).mpr ⟨0, c, rfl⟩⟩ : ↥Sm) • x := Subtype.ext (by
      rw [coe_smul, sgen_val, Sm_coe_mk _ _, hxv, thm_mul, hc]
      exact thm_eq_of_eq_eq _ _ _ _ (by simp) (by simp [zero_add, zero_mul]))
    refine Submodule.span_le.mpr ?_
    intro y hy
    simp only [Set.mem_singleton_iff] at hy
    rw [hy, heq]
    exact Submodule.smul_mem I ⟨thm 0 c, (Sm_mem (thm 0 c)).mpr ⟨0, c, rfl⟩⟩ hxI

set_option maxHeartbeats 2000000 in
lemma all_left_atoms (I : Submodule ↥Sm ↥Sm) (hI : IsAtom I) : I = VL := by
  obtain ⟨x, hxI, hx0⟩ := bot_le_exists I hI.1
  have hVL : VL ≤ I := VL_le_of_elem I x hxI hx0
  exact ((hI.ne_bot_iff_eq hVL).mp VL_ne_bot).symm

set_option maxHeartbeats 2000000 in
lemma socleLeft : leftSocle ↥Sm = VL := by
  unfold leftSocle
  refine le_antisymm (sSup_le fun I hI => by rw [all_left_atoms I hI]) ?_
  exact le_sSup VL_isAtom

set_option maxHeartbeats 2000000 in
instance socleLeftPrincipal : (leftSocle ↥Sm).IsPrincipal := ⟨sgen, by rw [socleLeft]⟩

/-! ### Fraction representation of `KK` -/

set_option maxHeartbeats 2000000 in
lemma alpha_alg (p : Poly) : alpha (algebraMap Poly KK p) = algebraMap Poly KK (sh p) := by
  rw [show alpha = IsLocalization.map (R := Poly) (M := nonZeroDivisors Poly) KK sh alpha_hy
      from rfl,
    ← IsLocalization.mk'_one (M := nonZeroDivisors Poly) KK p,
    IsLocalization.map_mk',
    ← IsLocalization.mk'_one (M := nonZeroDivisors Poly) KK (sh p)]
  refine congrArg (IsLocalization.mk' (M := nonZeroDivisors Poly) KK (sh p)) ?_
  exact Subtype.ext (map_one sh)

set_option maxHeartbeats 2000000 in
lemma fr (z : KK) : ∃ (r : Poly) (d : Poly) (w : KK), d ∈ nonZeroDivisors Poly ∧
    z * algebraMap Poly KK d = algebraMap Poly KK r ∧
    z = algebraMap Poly KK r * w ∧ w * algebraMap Poly KK d = 1 := by
  obtain ⟨⟨r, d⟩, hsurj⟩ := IsLocalization.surj (nonZeroDivisors Poly) z
  obtain ⟨c, hc⟩ := inv_ex (algebraMap Poly KK d) (alamap_ne_zero d.property)
  refine ⟨r, ↑d, c, d.property, hsurj, ?_, hc⟩
  refine mul_right_cancel₀ (alamap_ne_zero d.property) ?_
  rw [hsurj, mul_assoc, hc, mul_one]

/-! ### Independence of the powers of `X 0` -/

set_option maxHeartbeats 2000000 in
abbrev M0 (k : ℕ) : KK := algebraMap Poly KK (MvPolynomial.X (0 : ℕ) ^ k)

set_option maxHeartbeats 2000000 in
lemma alg_KK_inj (q : Poly) : algebraMap Poly KK q = 0 → q = 0 := by
  intro hq
  exact (IsLocalization.injective KK (le_refl _)) (hq.trans (map_zero (algebraMap Poly KK)).symm)

set_option maxHeartbeats 2000000 in
lemma sum_fin_range (n : ℕ) (f : ℕ → KK) :
    ∑ j : Fin n, f ↑j = ∑ k ∈ Finset.range n, f k :=
  Fin.sum_univ_eq_sum_range f n

set_option maxHeartbeats 2000000 in
lemma LIcore (J : ℕ) (N : ℕ → KK)
    (h : ∑ j ∈ Finset.range (J + 1), M0 j * alpha (N j) = 0) :
    ∀ k : ℕ, k ≤ J → N k = 0 := by
  classical
  have hrep : ∀ k : ℕ, ∃ r : Poly, ∃ d : Poly, ∃ w : KK,
      d ∈ nonZeroDivisors Poly ∧ N k * algebraMap Poly KK d = algebraMap Poly KK r ∧
      N k = algebraMap Poly KK r * w ∧ w * algebraMap Poly KK d = 1 := fun k => fr (N k)
  choose r d w hd using hrep
  have hr : ∀ k : ℕ, d k ∈ nonZeroDivisors Poly := fun k => (hd k).1
  have hrd : ∀ k : ℕ, N k * algebraMap Poly KK (d k) = algebraMap Poly KK (r k) :=
    fun k => (hd k).2.1
  have hNmul : ∀ k : ℕ, N k = algebraMap Poly KK (r k) * w k := fun k => (hd k).2.2.1
  set D : Poly := ∏ j ∈ Finset.range (J + 1), d j with hD
  set Pj : ℕ → Poly := fun j => ∏ l ∈ (Finset.range (J + 1)).erase j, d l with hPj
  have hDsplit : ∀ j : ℕ, j ∈ Finset.range (J + 1) → D = d j * Pj j := fun j hj => by
    rw [hD, hPj]
    exact (Finset.mul_prod_erase _ _ hj).symm
  have key : ∀ j : ℕ, j ∈ Finset.range (J + 1) →
      (M0 j * alpha (N j)) * algebraMap Poly KK (sh D) =
        algebraMap Poly KK ((MvPolynomial.X (0 : ℕ) ^ j) * sh (r j * Pj j)) := by
    intro j hj
    have e1 : alpha (N j) * algebraMap Poly KK (sh D) = algebraMap Poly KK (sh (r j * Pj j)) := by
      rw [← alpha_alg D, ← map_mul alpha]
      have hND : (N j : KK) * algebraMap Poly KK D = algebraMap Poly KK (r j * Pj j) := by
        rw [hDsplit j hj, map_mul, ← mul_assoc, hrd j, ← map_mul]
      rw [hND, alpha_alg]
    rw [mul_assoc, e1, ← map_mul (algebraMap Poly KK) (MvPolynomial.X (0 : ℕ) ^ j) (sh (r j * Pj j))]
  have hsummul : ∑ j ∈ Finset.range (J + 1),
      (M0 j * alpha (N j)) * algebraMap Poly KK (sh D) = 0 := by
    rw [← Finset.sum_mul, h, zero_mul]
  have hstep : algebraMap Poly KK
      (∑ j ∈ Finset.range (J + 1),
        (MvPolynomial.X (0 : ℕ) ^ j) * sh (r j * Pj j)) = 0 := by
    calc algebraMap Poly KK (∑ j ∈ Finset.range (J + 1),
        (MvPolynomial.X (0 : ℕ) ^ j) * sh (r j * Pj j))
        = ∑ j ∈ Finset.range (J + 1),
            algebraMap Poly KK ((MvPolynomial.X (0 : ℕ) ^ j) * sh (r j * Pj j)) :=
          (map_sum (algebraMap Poly KK)
            (fun j => (MvPolynomial.X (0 : ℕ) ^ j) * sh (r j * Pj j))
            (Finset.range (J + 1)))
      _ = ∑ j ∈ Finset.range (J + 1),
            (M0 j * alpha (N j)) * algebraMap Poly KK (sh D) :=
          Finset.sum_congr rfl fun j hj => (key j hj).symm
      _ = 0 := hsummul
  have hsum0 : ∑ j ∈ Finset.range (J + 1),
      (MvPolynomial.X (0 : ℕ) ^ j) * sh (r j * Pj j) = 0 := alg_KK_inj _ hstep
  have hpsum : ∑ j ∈ Finset.range (J + 1),
      sh (r j * Pj j) * (MvPolynomial.X (0 : ℕ) ^ j) = 0 := by
    rw [← hsum0]
    exact Finset.sum_congr rfl fun j _ => by ring
  obtain hpeel := peel J (fun k => r k * Pj k) hpsum
  intro k hk
  have hp0 : Pj k ≠ 0 := by
    rw [hPj]
    exact Finset.prod_ne_zero_iff.mpr
      fun l _ => mem_nonZeroDivisors_iff_ne_zero.mp (hr l)
  have hr0 : r k = 0 := by
    rcases mul_eq_zero.mp (hpeel k hk) with h1 | h2
    · exact h1
    · exact absurd h2 hp0
  rw [hNmul k, hr0, map_zero, zero_mul]

set_option maxHeartbeats 2000000 in
/-- The linear map `a ↦ (j ↦ ∑ i, a i * cc i j)` used for the rank argument. -/
noncomputable def chi (cc : Fin (n + 1) → Fin n → KK) :
    (Fin (n + 1) → KK) →ₗ[KK] (Fin n → KK) :=
  LinearMap.mk
    (AddHom.mk (fun (a : Fin (n + 1) → KK) (i : Fin n) =>
        ∑ j ∈ Finset.univ, (a j) * cc j i)
      (fun x y => by
        funext i
        simp only [Pi.add_apply, add_mul]
        rw [Finset.sum_add_distrib]))
    (fun m a => by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
      exact Finset.sum_congr rfl fun j _ => by ring)

set_option maxHeartbeats 2000000 in
lemma chi_app (cc : Fin (n + 1) → Fin n → KK) (a : Fin (n + 1) → KK) (i : Fin n) :
    (chi cc a) (i : Fin n) = ∑ j ∈ Finset.univ, (a j) * cc j i := rfl

set_option maxHeartbeats 2000000 in
lemma FGbad (n : ℕ) (z : Fin n → KK)
    (h : ∀ t : KK, ∃ c : Fin n → KK, t = ∑ i, z i * alpha (c i)) : False := by
  classical
  have hpre : ∀ j : Fin (n + 1), ∃ c : Fin n → KK,
      M0 (j.val) = ∑ i, z i * alpha (c i) := fun j => h _
  choose cc hcc using hpre
  have hcc' : ∀ j : Fin (n + 1), M0 (j : ℕ) = ∑ i, z i * alpha (cc j i) := hcc
  have hza : ∀ m : Fin (n + 1) → KK, chi cc m = 0 → m = 0 := by
    intro a ha
    have hzero : ∑ j : Fin (n + 1), M0 (j : ℕ) * alpha (a j) = 0 := by
      have h1 : ∑ i : Fin n, z i * alpha ((chi cc a) (i : Fin n)) = 0 := by
        rw [ha]
        simp [Pi.zero_apply, map_zero, mul_zero]
      calc ∑ j : Fin (n + 1), M0 (j : ℕ) * alpha (a j)
          = ∑ j : Fin (n + 1), ∑ i : Fin n,
              z i * (alpha (a j) * alpha (cc j i)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hcc' j, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i : Fin n, ∑ j : Fin (n + 1),
              z i * (alpha (a j) * alpha (cc j i)) :=
            Finset.sum_comm.symm
        _ = ∑ i : Fin n, z i * alpha ((chi cc a) (i : Fin n)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [chi_app, map_sum, map_mul, Finset.mul_sum]
        _ = 0 := h1
    have hNj : ∀ j : Fin (n + 1),
        ((fun k : ℕ => if h' : k < n + 1 then a ⟨k, h'⟩ else 0) (j : ℕ)) = a j := by
      intro j
      show (if h' : (j : ℕ) < n + 1 then a ⟨(j : ℕ), h'⟩ else 0) = a j
      exact dif_pos (Fin.isLt j)
    have hzeroR : ∑ j ∈ Finset.range (n + 1),
        M0 j * alpha ((fun k : ℕ => if h' : k < n + 1 then a ⟨k, h'⟩ else 0) j) = 0 := by
      calc ∑ j ∈ Finset.range (n + 1),
          M0 j * alpha ((fun k : ℕ => if h' : k < n + 1 then a ⟨k, h'⟩ else 0) j)
          = ∑ j : Fin (n + 1), M0 (j : ℕ) * alpha
              ((fun k : ℕ => if h' : k < n + 1 then a ⟨k, h'⟩ else 0) (j : ℕ)) :=
            (sum_fin_range (n + 1) (fun k => M0 k * alpha
              ((fun k : ℕ => if h' : k < n + 1 then a ⟨k, h'⟩ else 0) k))).symm
        _ = ∑ j : Fin (n + 1), M0 (j : ℕ) * alpha (a j) :=
            Finset.sum_congr rfl fun i _ => by rw [hNj i]
        _ = 0 := hzero
    have hLI := LIcore n (fun k : ℕ => if h' : k < n + 1 then a ⟨k, h'⟩ else 0) hzeroR
    funext j
    show a j = (0 : Fin (n + 1) → KK) j
    rw [← hNj j]
    exact hLI (j : ℕ) (Nat.lt_succ_iff.mp (Fin.isLt j))
  have hχinj : Function.Injective (chi cc) := by
    intro a b hab
    have hsub : chi cc (a - b) = 0 := by
      rw [LinearMap.map_sub, hab, sub_self]
    exact sub_eq_zero.mp (hza (a - b) hsub)
  exact absurd (le_of_fin_injective (R := KK) (chi cc) hχinj) (by omega)

/-! ### The right socle -/

set_option maxHeartbeats 2000000 in
lemma sub_le_mem2 {P Q : Submodule (↥Sm)ᵐᵒᵖ ↥Sm} {x : ↥Sm} (h : P ≤ Q) (hx : x ∈ P) : x ∈ Q :=
  SetLike.le_def.mp h hx

set_option maxHeartbeats 2000000 in
lemma coe_op_smul (r : (↥Sm)ᵐᵒᵖ) (b : ↥Sm) :
    ((r • b : ↥Sm) : M2) = (b : M2) * ((MulOpposite.unop r : ↥Sm) : M2) := rfl

set_option maxHeartbeats 2000000 in
lemma coe_op_smul_op (M b : ↥Sm) :
    ((MulOpposite.op M • b : ↥Sm) : M2) = (b : M2) * ((M : ↥Sm) : M2) :=
  coe_op_smul (MulOpposite.op M) b

set_option maxHeartbeats 2000000 in
lemma coe_add (a b : ↥Sm) : ((a + b : ↥Sm) : M2) = (a : M2) + (b : M2) := rfl

set_option maxHeartbeats 2000000 in
def Vt : Submodule (↥Sm)ᵐᵒᵖ ↥Sm where
  carrier := {x | ∃ z : KK, (x : M2) = thm 0 z}
  zero_mem' := ⟨0, coe_zero.trans thm_zero.symm⟩
  add_mem' := by
    intro a b ha hb
    obtain ⟨z, hz⟩ := Set.mem_setOf_eq.mp ha
    obtain ⟨z', hz'⟩ := Set.mem_setOf_eq.mp hb
    exact Set.mem_setOf_eq.mpr ⟨z + z', by rw [coe_add, hz, hz', thm_add, add_zero]⟩
  smul_mem' := by
    intro c x hx
    obtain ⟨u, v, huv⟩ :=
      (Sm_mem (↑(MulOpposite.unop c) : M2)).mp (MulOpposite.unop c).property
    obtain ⟨z, hz⟩ := Set.mem_setOf_eq.mp hx
    refine Set.mem_setOf_eq.mpr ⟨z * alpha u, ?_⟩
    rw [coe_op_smul, hz, huv, thm_mul]
    exact thm_eq_of_eq_eq _ _ _ _ (by simp) (by simp)

set_option maxHeartbeats 2000000 in
lemma Vt_carrier (x : ↥Sm) : x ∈ Vt ↔ ∃ z : KK, (x : M2) = thm 0 z := Iff.rfl

set_option maxHeartbeats 2000000 in
def Rgen (t : KK) : ↥Sm := ⟨thm 0 t, (Sm_mem (thm 0 t)).mpr ⟨0, t, rfl⟩⟩

set_option maxHeartbeats 2000000 in
lemma Rgen_coe (t : KK) : ((Rgen t : ↥Sm) : M2) = thm 0 t := rfl

set_option maxHeartbeats 2000000 in
lemma Rgen_ne_zero (t : KK) (ht : t ≠ 0) : Rgen t ≠ 0 := by
  intro h
  have hh : ((Rgen t : ↥Sm) : M2) 0 1 = t := thm_01 (0 : KK) t
  rw [h, coe_zero, Matrix.zero_apply] at hh
  exact ht hh.symm

set_option maxHeartbeats 2000000 in
def y1 : ↥Sm := ⟨thm (1 : KK) 0, (Sm_mem (thm (1 : KK) 0)).mpr ⟨1, 0, rfl⟩⟩

set_option maxHeartbeats 2000000 in
lemma y1_coe : ((y1 : ↥Sm) : M2) = thm (1 : KK) 0 := rfl

set_option maxHeartbeats 2000000 in
lemma y1_notin_Vt : y1 ∉ Vt := by
  intro hm
  obtain ⟨z, hz⟩ := (Vt_carrier y1).mp hm
  have h11 : (thm (1 : KK) (0 : KK)) (0 : Fin 2) (0 : Fin 2) = (1 : KK) :=
    thm_00 (1 : KK) (0 : KK)
  rw [← y1_coe, hz, thm_00] at h11
  exact one_ne_zero h11.symm

set_option maxHeartbeats 2000000 in
def Lin (t : KK) : Submodule (↥Sm)ᵐᵒᵖ ↥Sm := Submodule.span (↥Sm)ᵐᵒᵖ {Rgen t}

set_option maxHeartbeats 2000000 in
lemma Lin_le_Vt (t : KK) : Lin t ≤ Vt :=
  Submodule.span_le.mpr fun y hy => by
    simp only [Set.mem_singleton_iff] at hy
    subst hy
    exact (Vt_carrier (Rgen t)).mpr ⟨t, rfl⟩

set_option maxHeartbeats 2000000 in
lemma Lin_mem (x : ↥Sm) (t : KK) (hx : (x : M2) = thm 0 t) : x ∈ Lin t := by
  simp only [Lin, Submodule.mem_span_singleton]
  refine ⟨MulOpposite.op y1, ?_⟩
  apply Subtype.ext
  rw [coe_op_smul_op, Rgen_coe, y1_coe, hx, thm_mul]
  exact thm_eq_of_eq_eq _ _ _ _ (by simp) (by simp [alpha_one, add_zero])

set_option maxHeartbeats 2000000 in
lemma Lin_atom (t : KK) (ht0 : t ≠ 0) : IsAtom (Lin t : Submodule (↥Sm)ᵐᵒᵖ ↥Sm) := by
  refine ⟨fun h => ?_, fun J hJ => ?_⟩
  · have hmem : Rgen t ∈ Lin t := Submodule.mem_span_singleton_self (Rgen t)
    exact Rgen_ne_zero t ht0 (eq_zero_of_mem_bot h hmem)
  · by_contra hJ0
    obtain ⟨x, hxJ, hx0⟩ := bot_le_exists J hJ0
    have hxLin : x ∈ Lin t := sub_le_mem2 (le_of_lt hJ) hxJ
    simp only [Lin, Submodule.mem_span_singleton] at hxLin
    obtain ⟨c, hc⟩ := hxLin
    obtain ⟨u, v, huv⟩ :=
      (Sm_mem (↑(MulOpposite.unop c) : M2)).mp (MulOpposite.unop c).property
    have hxv : (x : M2) = thm 0 (t * alpha u) := by
      rw [← hc, coe_op_smul, Rgen_coe, huv, thm_mul]
      exact thm_eq_of_eq_eq _ _ _ _ (by simp) (by simp)
    have hu0 : u ≠ 0 := by
      intro hz0
      apply hx0
      apply Subtype.ext
      rw [hxv, hz0, map_zero, mul_zero, thm_zero, coe_zero]
    obtain ⟨c', hc'⟩ := inv_ex u hu0
    have hRgen : Rgen t = (MulOpposite.op (⟨thm c' 0,
        (Sm_mem (thm c' 0)).mpr ⟨c', 0, rfl⟩⟩ : ↥Sm)) • x := Subtype.ext (by
      rw [coe_op_smul_op, Sm_coe_mk _ _, hxv, Rgen_coe, thm_mul, mul_assoc,
        ← map_mul alpha, mul_comm u c', hc', map_one alpha, mul_one]
      exact thm_eq_of_eq_eq _ _ _ _ (by simp) (by simp))
    have hLinle : Lin t ≤ J := Submodule.span_le.mpr fun y hy => by
      simp only [Set.mem_singleton_iff] at hy
      rw [hy, hRgen]
      exact Submodule.smul_mem J (MulOpposite.op (⟨thm c' 0,
        (Sm_mem (thm c' 0)).mpr ⟨c', 0, rfl⟩⟩ : ↥Sm)) hxJ
    exact ne_of_lt hJ (le_antisymm (le_of_lt hJ) hLinle)

set_option maxHeartbeats 2000000 in
lemma isAtom_top_false : ¬ IsAtom (⊤ : Submodule (↥Sm)ᵐᵒᵖ ↥Sm) := by
  have hVtne : Vt ≠ ⊥ := by
    have hmem : Rgen (1 : KK) ∈ Vt := (Vt_carrier (Rgen (1 : KK))).mpr ⟨1, rfl⟩
    intro hh
    exact Rgen_ne_zero (1 : KK) one_ne_zero (eq_zero_of_mem_bot hh hmem)
  have hVtneTop : ¬ Vt = ⊤ := by
    intro hh
    apply y1_notin_Vt
    rw [hh]
    exact Submodule.mem_top
  intro hI
  exact hVtne (hI.2 (Vt) (lt_of_le_of_ne le_top hVtneTop))

set_option maxHeartbeats 2000000 in
lemma right_span_top (x : ↥Sm) (u : KK) (hu0 : u ≠ 0) (hxv : (x : M2) = thm u v) :
    (⊤ : Submodule (↥Sm)ᵐᵒᵖ ↥Sm) ≤ Submodule.span (↥Sm)ᵐᵒᵖ {x} := by
  intro y _
  obtain ⟨U, hU⟩ := inv_ex u hu0
  obtain ⟨s, w, hyv⟩ := (Sm_mem (y : M2)).mp y.property
  have hval : (u * (U * s) : KK) = s := by
    rw [← mul_assoc, mul_comm u U, hU, one_mul]
  have hval2 : (u * (U * (w - v * alpha (U * s))) + v * alpha (U * s) : KK) = w := by
    rw [← mul_assoc, mul_comm u U, hU, one_mul]
    ring
  have hRgen : (MulOpposite.op (⟨thm (U * s) (U * (w - v * alpha (U * s))),
      (Sm_mem (thm (U * s) (U * (w - v * alpha (U * s))))).mpr
        ⟨U * s, U * (w - v * alpha (U * s)), rfl⟩⟩ : ↥Sm)) • x = y := Subtype.ext (by
    rw [coe_op_smul_op, Sm_coe_mk _ _, hxv, hyv, thm_mul,
      show (u * (U * s) : KK) = s from hval,
      show (u * (U * (w - v * alpha (U * s))) + v * alpha (U * s) : KK) = w from hval2]
    )
  rw [Submodule.mem_span_singleton]
  exact ⟨MulOpposite.op (⟨thm (U * s) (U * (w - v * alpha (U * s))),
      (Sm_mem (thm (U * s) (U * (w - v * alpha (U * s))))).mpr
        ⟨U * s, U * (w - v * alpha (U * s)), rfl⟩⟩ : ↥Sm), hRgen⟩

set_option maxHeartbeats 2000000 in
lemma right_atom (I : Submodule (↥Sm)ᵐᵒᵖ ↥Sm) (hI : IsAtom I) : I ≤ Vt := by
  obtain ⟨x, hxI, hx0⟩ := bot_le_exists I hI.1
  obtain ⟨u, v, hxv⟩ := (Sm_mem (x : M2)).mp x.property
  rcases eq_or_ne u 0 with hu | hu
  · by_cases hIle : ∀ y : ↥Sm, y ∈ I → y ∈ Vt
    · exact hIle
    · have hyex : ∃ y, y ∈ I ∧ y ∉ Vt := by
        by_contra hcontra
        exact hIle fun y hy => by
          by_contra hyn
          exact (hcontra ⟨y, hy, hyn⟩).elim
      obtain ⟨y, hyI, hyVt⟩ := hyex
      obtain ⟨u', v', hyv⟩ := (Sm_mem (y : M2)).mp y.property
      have hu'0 : u' ≠ 0 := fun h0 =>
        hyVt ((Vt_carrier y).mpr ⟨v', by rw [hyv, h0]⟩)
      have hsub : Submodule.span (↥Sm)ᵐᵒᵖ {y} ≤ I :=
        Submodule.span_le.mpr fun z hz => by
          simp only [Set.mem_singleton_iff] at hz
          rw [hz]
          exact hyI
      have hIeq : I = ⊤ :=
        le_antisymm le_top (le_trans (right_span_top y u' hu'0 hyv) hsub)
      rw [hIeq] at hI
      exact (isAtom_top_false hI).elim
  · have hsub : Submodule.span (↥Sm)ᵐᵒᵖ {x} ≤ I :=
      Submodule.span_le.mpr fun z hz => by
        simp only [Set.mem_singleton_iff] at hz
        rw [hz]
        exact hxI
    have hIeq : I = ⊤ :=
      le_antisymm le_top (le_trans (right_span_top x u hu hxv) hsub)
    rw [hIeq] at hI
    exact (isAtom_top_false hI).elim

set_option maxHeartbeats 2000000 in
lemma socleRight : rightSocle ↥Sm = Vt := by
  unfold rightSocle
  refine le_antisymm (sSup_le fun I hI => right_atom I hI) ?_
  intro x hx
  obtain ⟨t, hxv⟩ := (Vt_carrier x).mp hx
  rcases eq_or_ne t 0 with h0 | h0
  · have hx0 : x = (0 : ↥Sm) :=
      Subtype.ext (by rw [hxv, h0, thm_zero]; exact coe_zero.symm)
    rw [hx0]
    exact Submodule.zero_mem _
  · exact sub_le_mem2 (le_sSup (Lin_atom t h0)) (Lin_mem x t hxv)

set_option maxHeartbeats 2000000 in
lemma coe_finset_sum {ι : Type*} (F : ι → ↥Sm) (s : Finset ι) :
    ((∑ i ∈ s, F i : ↥Sm) : M2) = ∑ i ∈ s, ((F i : ↥Sm) : M2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, coe_add, ih, Finset.sum_insert ha]

set_option maxHeartbeats 2000000 in
lemma coe_finset_range (S : Finset ↥Sm) :
    (↑S : Set ↥Sm) = Set.range (fun i : ↥S => (i : ↥Sm)) := by
  ext y
  simp

set_option maxHeartbeats 2000000 in
lemma Vt_notFG : ¬ (Vt).FG := by
  classical
  intro hfg
  obtain ⟨S, hS⟩ := hfg
  rw [coe_finset_range S] at hS
  have hmemS : ∀ i : ↥S, (i : ↥Sm) ∈ Vt := by
    intro i
    have hi : Set.range (fun j : ↥S => (j : ↥Sm)) ⊆ Vt := by
      rw [← hS]
      exact Submodule.subset_span
    exact hi (Set.mem_range_self i)
  have hV0 : ∀ i : ↥S, ∃ z : KK, ((i : ↥Sm) : M2) = thm 0 z :=
    fun i => (Vt_carrier i).mp (hmemS i)
  choose Vg hVg using hV0
  have e : ↥S ≃ Fin (Fintype.card ↥S) := Fintype.equivFin ↥S
  have key : ∀ t : KK, ∃ c : Fin (Fintype.card ↥S) → KK,
      t = ∑ i, Vg (e.symm i) * alpha (c i) := by
    intro t
    have h0 : ((⟨thm 0 t, (Sm_mem (thm 0 t)).mpr ⟨0, t, rfl⟩⟩ : ↥Sm)) ∈ Vt :=
      (Vt_carrier _).mpr ⟨t, rfl⟩
    rw [← hS, Submodule.mem_span_range_iff_exists_fun (R := (↥Sm)ᵐᵒᵖ)] at h0
    obtain ⟨cm, hsum⟩ := h0
    have hc0 : ∀ j : ↥S, ∃ a b : KK,
        ((MulOpposite.unop (cm j) : ↥Sm) : M2) = thm a b :=
      fun j => (Sm_mem (↑(MulOpposite.unop (cm j)) : M2)).mp
        (MulOpposite.unop (cm j)).property
    choose cmu cmv hcmu using hc0
    have hterm : ∀ j : ↥S,
        ((cm j • (j : ↥Sm) : ↥Sm) : M2) = thm 0 (Vg j * alpha (cmu j)) := by
      intro j
      rw [coe_op_smul, hVg j, hcmu j, thm_mul]
      exact thm_eq_of_eq_eq _ _ _ _ (by simp) (by simp)
    have hsumM2 : ((⟨thm 0 t, (Sm_mem (thm 0 t)).mpr ⟨0, t, rfl⟩⟩ : ↥Sm) : M2) =
        ∑ j ∈ Finset.univ, ((cm j • (j : ↥Sm) : ↥Sm) : M2) := by
      rw [← hsum, coe_finset_sum]
    have hsumT : ((⟨thm 0 t, (Sm_mem (thm 0 t)).mpr ⟨0, t, rfl⟩⟩ : ↥Sm) : M2) 0 1 =
        ∑ j ∈ Finset.univ, Vg j * alpha (cmu j) := by
      rw [hsumM2, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hterm j, thm_01]
    have hfinal : t = ∑ j : ↥S, Vg j * alpha (cmu j) := by
      rw [← hsumT, Sm_coe_mk _ _, thm_01]
    refine ⟨fun i => cmu (e.symm i), ?_⟩
    rw [hfinal]
    exact (Equiv.sum_comp e.symm (fun j : ↥S => Vg j * alpha (cmu j))).symm
  exact FGbad (Fintype.card ↥S) (fun i : Fin (Fintype.card ↥S) => Vg (e.symm i)) key

set_option maxHeartbeats 2000000 in
theorem main167980 :
    (∃ (R : Type) (_ : Ring R), (leftSocle R).IsPrincipal ∧
      ¬ ∃ N : Submodule Rᵐᵒᵖ R, N.FG ∧ (N : Set R) = leftSocle R) ∧
    (∃ (R : Type) (_ : Ring R),
      (∃ N : Submodule R R, N.IsPrincipal ∧ (N : Set R) = rightSocle R) ∧
      ¬ (rightSocle R).FG) := by
  have hVLprincipal : (VL : Submodule ↥Sm ↥Sm).IsPrincipal := ⟨sgen, rfl⟩
  have hVLVt : ∀ y : ↥Sm, y ∈ VL ↔ y ∈ Vt :=
    fun y => ⟨fun hy => (Vt_carrier y).mpr ((VL_carrier y).mp hy),
              fun hy => (VL_carrier y).mpr ((Vt_carrier y).mp hy)⟩
  have hsetVLVt : (VL : Set ↥Sm) = (Vt : Set ↥Sm) := Set.ext hVLVt
  refine ⟨⟨↥Sm, inferInstance, socleLeftPrincipal, ?_⟩,
    ⟨↥Sm, inferInstance, ⟨VL, hVLprincipal, ?_⟩, ?_⟩⟩
  · intro hN
    obtain ⟨N, hNfg, hNeq⟩ := hN
    rw [socleLeft, hsetVLVt] at hNeq
    rw [SetLike.ext' hNeq] at hNfg
    exact Vt_notFG hNfg
  · rw [socleRight]
    exact hsetVLVt
  · rw [socleRight]
    exact Vt_notFG

end
end AuxBlock

theorem OMA.solution : type_of% @OMA.S_mo_167980.main := by
  exact AuxBlock.main167980
