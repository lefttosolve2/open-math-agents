import OMAStatements.S_mo_435493

/-!
Proof of MathOverflow 435493 (Can a laser hit all the mirrors out of order?).

We construct a 16-mirror configuration in `ℝ^3` consisting of two stacked regular octagons
of unit radius at heights `0` and `H = √(2 + 2√2)`. All 16 points lie on a common sphere
centered at `(0, 0, H / 2)`, which immediately prevents any mirror from lying on the open
line segment between two other mirrors.

The first cycle `X` visits all 16 mirrors so that every mirror is the image of the base vertex
`A_0 = (1, 0, 0)` and its two neighbors `{A_5, B_2}` under an affine isometry of the octagonal
prism. At `A_0`, the ratio of the two incident edge lengths is `√2`, making the sum of unit
neighbor vectors lie in the `xz`-plane (`y = 0`, `z = H / D > 0`). Thus the mirror normal at
every vertex lies in its radial-vertical plane and every reflection angle is the same constant.
Reflecting the entire cycle across the `xz`-plane yields a second cycle `X ∘ σ = M ∘ X` via
an involution `σ` that is neither a cyclic shift nor a reversal (in fact the two cycles are
edge-disjoint), yet preserves every mirror's normal vector and reflection angle.
-/

namespace OMA.P_mo_435493

open OMA.S_mo_435493

abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Construct a vector in `ℝ^3` from its three coordinates. -/
noncomputable def mkE (x y z : ℝ) : E :=
  WithLp.toLp 2 ![x, y, z]

@[simp] lemma mkE_0 (x y z : ℝ) : (mkE x y z) 0 = x := rfl
@[simp] lemma mkE_1 (x y z : ℝ) : (mkE x y z) 1 = y := rfl
@[simp] lemma mkE_2 (x y z : ℝ) : (mkE x y z) 2 = z := rfl

lemma E_ext {u v : E} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Unit normalization `‖v‖⁻¹ • v`. -/
noncomputable def unit (v : E) : E :=
  ‖v‖⁻¹ • v

lemma unit_neg (v : E) : unit (-v) = -unit v := by
  simp [unit, norm_neg, smul_neg]

lemma unit_map (L : E ≃ₗᵢ[ℝ] E) (v : E) : unit (L v) = L (unit v) := by
  simp [unit, L.norm_map, map_smul]

lemma velocity_eq_unit {k : ℕ} (X : Fin k → E) (j : Fin k) :
    velocity X j = unit (X (next j) - X j) := rfl

lemma velocity_comp_isometry {k : ℕ} (L : E ≃ₗᵢ[ℝ] E) (X : Fin k → E) (j : Fin k) :
    velocity (L ∘ X) j = L (velocity X j) := by
  simp [velocity, Function.comp, ← map_sub, L.norm_map, map_smul]

lemma normal_comp_isometry {k : ℕ} (L : E ≃ₗᵢ[ℝ] E) (X : Fin k → E) (j : Fin k) :
    normal (L ∘ X) j = L (normal X j) := by
  simp [normal, velocity_comp_isometry, ← map_sub, L.norm_map, map_smul]

lemma reflectionAngle_comp_isometry {k : ℕ} (L : E ≃ₗᵢ[ℝ] E) (X : Fin k → E) (j : Fin k) :
    reflectionAngle (L ∘ X) j = reflectionAngle X j := by
  simp [reflectionAngle, velocity_comp_isometry, L.inner_map_map]

lemma norm_sq_eq_coords (v : E) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

/-- No point on a sphere lies on the open segment between two distinct points of that sphere. -/
lemma not_mem_openSegment_of_norm_sub_eq {c p q r : E} {rad : ℝ}
    (hp : ‖p - c‖ = rad) (hq : ‖q - c‖ = rad) (hr : ‖r - c‖ = rad) (hpq : p ≠ q) :
    r ∉ openSegment ℝ p q := by
  rintro ⟨s, t, hs, ht, hst, hcomb⟩
  have hrc : r - c = s • (p - c) + t • (q - c) := by
    calc
      r - c = (s • p + t • q) - (s + t) • c := by rw [hcomb, hst, one_smul]
      _ = s • (p - c) + t • (q - c) := by
        rw [add_smul, smul_sub, smul_sub]
        abel
  have hsq1 : ‖r - c‖ ^ 2 =
      s ^ 2 * ‖p - c‖ ^ 2 + 2 * (s * t) * inner ℝ (p - c) (q - c) + t ^ 2 * ‖q - c‖ ^ 2 := by
    rw [hrc, norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hs.le,
      Real.norm_of_nonneg ht.le, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    ring
  have hsq2 : ‖p - q‖ ^ 2 =
      ‖p - c‖ ^ 2 - 2 * inner ℝ (p - c) (q - c) + ‖q - c‖ ^ 2 := by
    have hsub : p - q = (p - c) - (q - c) := by abel
    rw [hsub, norm_sub_sq_real]
  have hpos : 0 < ‖p - q‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hpq))
  have hst_pos : 0 < s * t := mul_pos hs ht
  rw [hp, hq, hr] at hsq1
  rw [hp, hq] at hsq2
  have hzero : s * t * ‖p - q‖ ^ 2 = 0 := by
    calc
      s * t * ‖p - q‖ ^ 2 = s * t * (2 * rad ^ 2 - 2 * inner ℝ (p - c) (q - c)) := by
        rw [hsq2]; ring
      _ = ((s + t) ^ 2 - s ^ 2 - t ^ 2) * rad ^ 2 - 2 * (s * t) * inner ℝ (p - c) (q - c) := by
        ring
      _ = (1 - s ^ 2 - t ^ 2) * rad ^ 2 - 2 * (s * t) * inner ℝ (p - c) (q - c) := by
        rw [hst]; ring
      _ = 0 := by linarith [hsq1]
  exact (mul_pos hst_pos hpos).ne' hzero

/-! ### Geometric constants and symmetries of the octagonal prism -/

noncomputable def a : ℝ := Real.sqrt 2

noncomputable def H : ℝ := Real.sqrt (2 + 2 * a)

lemma ha_pos : 0 < a := Real.sqrt_pos.mpr (by norm_num)

lemma ha_sq : a ^ 2 = 2 := Real.sq_sqrt (by norm_num)

lemma hH_pos : 0 < H := Real.sqrt_pos.mpr (by linarith [ha_pos])

lemma hH_sq : H ^ 2 = 2 + 2 * a := Real.sq_sqrt (by linarith [ha_pos])

/-- Reflection across the `xz`-plane: `(x, y, z) ↦ (x, -y, z)`. -/
noncomputable def M : E ≃ₗᵢ[ℝ] E where
  toFun v := mkE (v 0) (-v 1) (v 2)
  invFun v := mkE (v 0) (-v 1) (v 2)
  left_inv v := by
    apply E_ext <;> simp
  right_inv v := by
    apply E_ext <;> simp
  map_add' u v := by
    apply E_ext
    · simp
    · simp; ring
    · simp
  map_smul' c v := by
    apply E_ext <;> simp
  norm_map' v := by
    change ‖mkE (v 0) (-v 1) (v 2)‖ = ‖v‖
    have hsq : ‖mkE (v 0) (-v 1) (v 2)‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [norm_sq_eq_coords, norm_sq_eq_coords]
      simp only [mkE_0, mkE_1, mkE_2]
      ring
    nlinarith [norm_nonneg (mkE (v 0) (-v 1) (v 2)), norm_nonneg v]

@[simp] lemma M_apply_0 (v : E) : (M v) 0 = v 0 := rfl
@[simp] lemma M_apply_1 (v : E) : (M v) 1 = -v 1 := rfl
@[simp] lemma M_apply_2 (v : E) : (M v) 2 = v 2 := rfl

/-- Linear vertical reflection `(x, y, z) ↦ (x, y, -z)`. -/
noncomputable def ZFlip : E ≃ₗᵢ[ℝ] E where
  toFun v := mkE (v 0) (v 1) (-v 2)
  invFun v := mkE (v 0) (v 1) (-v 2)
  left_inv v := by
    apply E_ext <;> simp
  right_inv v := by
    apply E_ext <;> simp
  map_add' u v := by
    apply E_ext
    · simp
    · simp
    · simp; ring
  map_smul' c v := by
    apply E_ext <;> simp
  norm_map' v := by
    change ‖mkE (v 0) (v 1) (-v 2)‖ = ‖v‖
    have hsq : ‖mkE (v 0) (v 1) (-v 2)‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [norm_sq_eq_coords, norm_sq_eq_coords]
      simp only [mkE_0, mkE_1, mkE_2]
      ring
    nlinarith [norm_nonneg (mkE (v 0) (v 1) (-v 2)), norm_nonneg v]

@[simp] lemma ZFlip_apply_0 (v : E) : (ZFlip v) 0 = v 0 := rfl
@[simp] lemma ZFlip_apply_1 (v : E) : (ZFlip v) 1 = v 1 := rfl
@[simp] lemma ZFlip_apply_2 (v : E) : (ZFlip v) 2 = -v 2 := rfl

/-- Affine vertical reflection across the plane `z = H / 2`. -/
noncomputable def S (v : E) : E :=
  ZFlip v + mkE 0 0 H

lemma S_sub (p q : E) : S q - S p = ZFlip (q - p) := by
  simp only [S, add_sub_add_right_eq_sub, map_sub]

/-- Rotation around the `z`-axis with cosine `c` and sine `s`. -/
noncomputable def rotOf (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) : E ≃ₗᵢ[ℝ] E where
  toFun v := mkE (c * v 0 - s * v 1) (s * v 0 + c * v 1) (v 2)
  invFun v := mkE (c * v 0 + s * v 1) (-s * v 0 + c * v 1) (v 2)
  left_inv v := by
    apply E_ext
    · simp only [mkE_0, mkE_1]
      calc c * (c * v 0 - s * v 1) + s * (s * v 0 + c * v 1) = (c ^ 2 + s ^ 2) * v 0 := by ring
        _ = v 0 := by rw [hcs, one_mul]
    · simp only [mkE_0, mkE_1]
      calc -s * (c * v 0 - s * v 1) + c * (s * v 0 + c * v 1) = (c ^ 2 + s ^ 2) * v 1 := by ring
        _ = v 1 := by rw [hcs, one_mul]
    · simp only [mkE_2]
  right_inv v := by
    apply E_ext
    · simp only [mkE_0, mkE_1]
      calc c * (c * v 0 + s * v 1) - s * (-s * v 0 + c * v 1) = (c ^ 2 + s ^ 2) * v 0 := by ring
        _ = v 0 := by rw [hcs, one_mul]
    · simp only [mkE_0, mkE_1]
      calc s * (c * v 0 + s * v 1) + c * (-s * v 0 + c * v 1) = (c ^ 2 + s ^ 2) * v 1 := by ring
        _ = v 1 := by rw [hcs, one_mul]
    · simp only [mkE_2]
  map_add' u v := by
    apply E_ext <;> simp only [PiLp.add_apply, mkE_0, mkE_1, mkE_2] <;> ring
  map_smul' r v := by
    apply E_ext <;>
      simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mkE_0, mkE_1, mkE_2] <;> ring
  norm_map' v := by
    change ‖mkE (c * v 0 - s * v 1) (s * v 0 + c * v 1) (v 2)‖ = ‖v‖
    have hsq : ‖mkE (c * v 0 - s * v 1) (s * v 0 + c * v 1) (v 2)‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [norm_sq_eq_coords, norm_sq_eq_coords]
      simp only [mkE_0, mkE_1, mkE_2]
      calc (c * v 0 - s * v 1) ^ 2 + (s * v 0 + c * v 1) ^ 2 + v 2 ^ 2
          = (c ^ 2 + s ^ 2) * (v 0 ^ 2 + v 1 ^ 2) + v 2 ^ 2 := by ring
        _ = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by rw [hcs, one_mul]
    nlinarith [norm_nonneg (mkE (c * v 0 - s * v 1) (s * v 0 + c * v 1) (v 2)), norm_nonneg v]

/-- Cosine of `k * π / 4` for `k : ZMod 8`. -/
noncomputable def cos8 (k : ZMod 8) : ℝ :=
  match k.val with
  | 0 => 1
  | 1 => a / 2
  | 2 => 0
  | 3 => -a / 2
  | 4 => -1
  | 5 => -a / 2
  | 6 => 0
  | _ => a / 2

/-- Sine of `k * π / 4` for `k : ZMod 8`. -/
noncomputable def sin8 (k : ZMod 8) : ℝ :=
  match k.val with
  | 0 => 0
  | 1 => a / 2
  | 2 => 1
  | 3 => a / 2
  | 4 => 0
  | 5 => -a / 2
  | 6 => -1
  | _ => -a / 2

@[simp] lemma cos8_0 : cos8 0 = 1 := rfl
@[simp] lemma cos8_1 : cos8 1 = a / 2 := rfl
@[simp] lemma cos8_2 : cos8 2 = 0 := rfl
@[simp] lemma cos8_3 : cos8 3 = -a / 2 := rfl
@[simp] lemma cos8_4 : cos8 4 = -1 := rfl
@[simp] lemma cos8_5 : cos8 5 = -a / 2 := rfl
@[simp] lemma cos8_6 : cos8 6 = 0 := rfl
@[simp] lemma cos8_7 : cos8 7 = a / 2 := rfl

@[simp] lemma sin8_0 : sin8 0 = 0 := rfl
@[simp] lemma sin8_1 : sin8 1 = a / 2 := rfl
@[simp] lemma sin8_2 : sin8 2 = 1 := rfl
@[simp] lemma sin8_3 : sin8 3 = a / 2 := rfl
@[simp] lemma sin8_4 : sin8 4 = 0 := rfl
@[simp] lemma sin8_5 : sin8 5 = -a / 2 := rfl
@[simp] lemma sin8_6 : sin8 6 = -1 := rfl
@[simp] lemma sin8_7 : sin8 7 = -a / 2 := rfl

lemma cos8_sq_add_sin8_sq (k : ZMod 8) : cos8 k ^ 2 + sin8 k ^ 2 = 1 := by
  fin_cases k
  · change (1 : ℝ) ^ 2 + 0 ^ 2 = 1; ring
  · change (a / 2) ^ 2 + (a / 2) ^ 2 = 1; nlinarith [ha_sq]
  · change (0 : ℝ) ^ 2 + 1 ^ 2 = 1; ring
  · change (-a / 2) ^ 2 + (a / 2) ^ 2 = 1; nlinarith [ha_sq]
  · change (-1 : ℝ) ^ 2 + 0 ^ 2 = 1; ring
  · change (-a / 2) ^ 2 + (-a / 2) ^ 2 = 1; nlinarith [ha_sq]
  · change (0 : ℝ) ^ 2 + (-1) ^ 2 = 1; ring
  · change (a / 2) ^ 2 + (-a / 2) ^ 2 = 1; nlinarith [ha_sq]

lemma cos8_neg (k : ZMod 8) : cos8 (-k) = cos8 k := by
  fin_cases k <;> rfl

lemma sin8_neg (k : ZMod 8) : sin8 (-k) = -sin8 k := by
  fin_cases k
  · change (0 : ℝ) = -0; ring
  · change -a / 2 = -(a / 2); ring
  · change (-1 : ℝ) = -1; ring
  · change -a / 2 = -(a / 2); ring
  · change (0 : ℝ) = -0; ring
  · change a / 2 = -(-a / 2); ring
  · change (1 : ℝ) = -(-1); ring
  · change a / 2 = -(-a / 2); ring

lemma cos8_add_one (k : ZMod 8) :
    cos8 (k + 1) = a / 2 * cos8 k - a / 2 * sin8 k := by
  fin_cases k
  · change a / 2 = a / 2 * 1 - a / 2 * 0; ring
  · change (0 : ℝ) = a / 2 * (a / 2) - a / 2 * (a / 2); ring
  · change -a / 2 = a / 2 * 0 - a / 2 * 1; ring
  · change (-1 : ℝ) = a / 2 * (-a / 2) - a / 2 * (a / 2); nlinarith [ha_sq]
  · change -a / 2 = a / 2 * (-1) - a / 2 * 0; ring
  · change (0 : ℝ) = a / 2 * (-a / 2) - a / 2 * (-a / 2); ring
  · change a / 2 = a / 2 * 0 - a / 2 * (-1); ring
  · change (1 : ℝ) = a / 2 * (a / 2) - a / 2 * (-a / 2); nlinarith [ha_sq]

lemma sin8_add_one (k : ZMod 8) :
    sin8 (k + 1) = a / 2 * cos8 k + a / 2 * sin8 k := by
  fin_cases k
  · change a / 2 = a / 2 * 1 + a / 2 * 0; ring
  · change (1 : ℝ) = a / 2 * (a / 2) + a / 2 * (a / 2); nlinarith [ha_sq]
  · change a / 2 = a / 2 * 0 + a / 2 * 1; ring
  · change (0 : ℝ) = a / 2 * (-a / 2) + a / 2 * (a / 2); ring
  · change -a / 2 = a / 2 * (-1) + a / 2 * 0; ring
  · change (-1 : ℝ) = a / 2 * (-a / 2) + a / 2 * (-a / 2); nlinarith [ha_sq]
  · change -a / 2 = a / 2 * 0 + a / 2 * (-1); ring
  · change (0 : ℝ) = a / 2 * (a / 2) + a / 2 * (-a / 2); ring

/-- Rotation by `k * π / 4` around the `z`-axis. -/
noncomputable def rot (k : ZMod 8) : E ≃ₗᵢ[ℝ] E :=
  rotOf (cos8 k) (sin8 k) (cos8_sq_add_sin8_sq k)

@[simp] lemma rot_apply_0 (k : ZMod 8) (v : E) :
    (rot k v) 0 = cos8 k * v 0 - sin8 k * v 1 := rfl
@[simp] lemma rot_apply_1 (k : ZMod 8) (v : E) :
    (rot k v) 1 = sin8 k * v 0 + cos8 k * v 1 := rfl
@[simp] lemma rot_apply_2 (k : ZMod 8) (v : E) :
    (rot k v) 2 = v 2 := rfl

lemma rot_zero (v : E) : rot 0 v = v := by
  apply E_ext <;> simp

lemma rot_one_rot (k : ZMod 8) (v : E) : rot 1 (rot k v) = rot (k + 1) v := by
  apply E_ext
  · simp only [rot_apply_0, rot_apply_1, cos8_add_one, sin8_add_one, cos8_1, sin8_1]
    ring
  · simp only [rot_apply_0, rot_apply_1, cos8_add_one, sin8_add_one, cos8_1, sin8_1]
    ring
  · simp

lemma rot_nat_rot (n : ℕ) (k : ZMod 8) (v : E) :
    rot (n : ZMod 8) (rot k v) = rot (k + n) v := by
  induction n with
  | zero => simp [rot_zero]
  | succ n ih =>
    have h1 : ((n + 1 : ℕ) : ZMod 8) = (n : ZMod 8) + 1 := by push_cast; ring
    have h2 : rot ((n : ZMod 8) + 1) (rot k v) = rot 1 (rot (n : ZMod 8) (rot k v)) := by
      rw [rot_one_rot]
    rw [h1, h2, ih, rot_one_rot, add_assoc]

lemma rot_rot (m k : ZMod 8) (v : E) : rot m (rot k v) = rot (k + m) v := by
  have hm : (m.val : ZMod 8) = m := ZMod.natCast_zmod_val m
  conv_lhs => rw [← hm]
  rw [rot_nat_rot, hm]

lemma M_rot (k : ZMod 8) (v : E) : M (rot k v) = rot (-k) (M v) := by
  apply E_ext
  · simp [cos8_neg, sin8_neg]
  · simp [cos8_neg, sin8_neg]; ring
  · simp

lemma M_ZFlip (v : E) : M (ZFlip v) = ZFlip (M v) := by
  apply E_ext <;> simp

lemma cos8_eq_one_iff (k : ZMod 8) : cos8 k = 1 ↔ k = 0 := by
  constructor
  · intro hk
    fin_cases k
    · rfl
    · change a / 2 = 1 at hk; nlinarith [ha_pos, ha_sq]
    · change (0 : ℝ) = 1 at hk; norm_num at hk
    · change -a / 2 = 1 at hk; nlinarith [ha_pos, ha_sq]
    · change (-1 : ℝ) = 1 at hk; norm_num at hk
    · change -a / 2 = 1 at hk; nlinarith [ha_pos, ha_sq]
    · change (0 : ℝ) = 1 at hk; norm_num at hk
    · change a / 2 = 1 at hk; nlinarith [ha_pos, ha_sq]
  · rintro rfl; rfl

/-! ### The 16 vertices of the stacked octagons -/

/-- Vertex `(b, k)` lies on the bottom (`b = false`, `z = 0`) or top (`b = true`, `z = H`)
regular octagon at angle `k * π / 4`. -/
noncomputable def pt (v : Bool × ZMod 8) : E :=
  mkE (cos8 v.2) (sin8 v.2) (if v.1 then H else 0)

lemma pt_eq_rot (b : Bool) (k : ZMod 8) :
    pt (b, k) = rot k (mkE 1 0 (if b then H else 0)) := by
  apply E_ext <;> simp [pt]

lemma rot_pt (m : ZMod 8) (v : Bool × ZMod 8) :
    rot m (pt v) = pt (v.1, v.2 + m) := by
  rcases v with ⟨b, k⟩
  rw [pt_eq_rot, rot_rot, ← pt_eq_rot]

lemma M_pt (v : Bool × ZMod 8) :
    M (pt v) = pt (v.1, -v.2) := by
  rcases v with ⟨b, k⟩
  apply E_ext <;> simp [pt, cos8_neg, sin8_neg]

lemma S_pt (v : Bool × ZMod 8) :
    S (pt v) = pt (!v.1, v.2) := by
  rcases v with ⟨b, k⟩
  cases b <;> apply E_ext <;> simp [S, pt]

lemma pt_injective : Function.Injective pt := by
  rintro ⟨b1, k1⟩ ⟨b2, k2⟩ h
  have hz : (if b1 then H else 0) = (if b2 then H else 0) := by
    have := congrArg (fun p : E => p 2) h
    simpa [pt] using this
  have hb : b1 = b2 := by
    cases b1 <;> cases b2
    · rfl
    · simp at hz; linarith [hH_pos]
    · simp at hz; linarith [hH_pos]
    · rfl
  subst hb
  have hrot : rot (-k1) (pt (b1, k1)) = rot (-k1) (pt (b1, k2)) := congrArg (rot (-k1)) h
  rw [rot_pt, rot_pt, add_neg_cancel] at hrot
  have hx : cos8 (k2 + -k1) = 1 := by
    have := congrArg (fun p : E => p 0) hrot
    simpa [pt] using this.symm
  have hk : k2 + -k1 = 0 := (cos8_eq_one_iff _).mp hx
  have hk' : k1 = k2 := by
    have := congrArg (· + k1) hk
    simpa [add_assoc] using this.symm
  subst hk'
  rfl

/-- All 16 vertices lie on the sphere centered at `(0, 0, H / 2)` of radius `√(1 + H^2 / 4)`. -/
noncomputable def sphereCenter : E := mkE 0 0 (H / 2)

noncomputable def sphereRadius : ℝ := Real.sqrt (1 + H ^ 2 / 4)

lemma pt_on_sphere (v : Bool × ZMod 8) : ‖pt v - sphereCenter‖ = sphereRadius := by
  have hsq : ‖pt v - sphereCenter‖ ^ 2 = 1 + H ^ 2 / 4 := by
    rw [norm_sq_eq_coords]
    rcases v with ⟨b, k⟩
    cases b
    · simp only [PiLp.sub_apply, pt, sphereCenter, mkE_0, mkE_1, mkE_2, Bool.false_eq_true,
        ↓reduceIte, sub_zero, zero_sub]
      linarith [cos8_sq_add_sin8_sq k]
    · simp only [PiLp.sub_apply, pt, sphereCenter, mkE_0, mkE_1, mkE_2, ↓reduceIte, sub_zero]
      linarith [cos8_sq_add_sin8_sq k]
  have hr : 0 ≤ 1 + H ^ 2 / 4 := by positivity
  have hrad_sq : sphereRadius ^ 2 = 1 + H ^ 2 / 4 := Real.sq_sqrt hr
  have hrad_nn : 0 ≤ sphereRadius := Real.sqrt_nonneg _
  nlinarith [norm_nonneg (pt v - sphereCenter)]

/-! ### Base vertex computation at `A_0 = (false, 0)` -/

noncomputable def v0 : E :=
  unit (pt (true, 2) - pt (false, 0)) + unit (pt (false, 5) - pt (false, 0))

lemma norm_B2_sub_A0_sq : ‖pt (true, 2) - pt (false, 0)‖ ^ 2 = 4 + 2 * a := by
  rw [norm_sq_eq_coords]
  simp only [PiLp.sub_apply, pt, mkE_0, mkE_1, mkE_2, ↓reduceIte, Bool.false_eq_true,
    cos8_2, cos8_0, sin8_2, sin8_0]
  linarith [hH_sq]

lemma norm_A5_sub_A0_sq : ‖pt (false, 5) - pt (false, 0)‖ ^ 2 = 2 + a := by
  rw [norm_sq_eq_coords]
  simp only [PiLp.sub_apply, pt, mkE_0, mkE_1, mkE_2, Bool.false_eq_true, ↓reduceIte,
    cos8_5, cos8_0, sin8_5, sin8_0]
  nlinarith [ha_sq]

lemma norm_B2_sub_A0_pos : 0 < ‖pt (true, 2) - pt (false, 0)‖ := by
  have hsq : 0 < ‖pt (true, 2) - pt (false, 0)‖ ^ 2 := by
    rw [norm_B2_sub_A0_sq]; linarith [ha_pos]
  nlinarith [norm_nonneg (pt (true, 2) - pt (false, 0))]

lemma norm_A5_sub_A0_pos : 0 < ‖pt (false, 5) - pt (false, 0)‖ := by
  have hsq : 0 < ‖pt (false, 5) - pt (false, 0)‖ ^ 2 := by
    rw [norm_A5_sub_A0_sq]; linarith [ha_pos]
  nlinarith [norm_nonneg (pt (false, 5) - pt (false, 0))]

lemma norm_B2_eq_a_mul_norm_A5 :
    ‖pt (true, 2) - pt (false, 0)‖ = a * ‖pt (false, 5) - pt (false, 0)‖ := by
  have hsq : ‖pt (true, 2) - pt (false, 0)‖ ^ 2 =
      (a * ‖pt (false, 5) - pt (false, 0)‖) ^ 2 := by
    rw [mul_pow, ha_sq, norm_B2_sub_A0_sq, norm_A5_sub_A0_sq]
    ring
  have hprod_pos : 0 < a * ‖pt (false, 5) - pt (false, 0)‖ :=
    mul_pos ha_pos norm_A5_sub_A0_pos
  nlinarith [norm_B2_sub_A0_pos, hprod_pos]

lemma v0_coord_1 : v0 1 = 0 := by
  have hinv : ‖pt (false, 5) - pt (false, 0)‖⁻¹ =
      a * ‖pt (true, 2) - pt (false, 0)‖⁻¹ := by
    have hD : ‖pt (true, 2) - pt (false, 0)‖ ≠ 0 := norm_B2_sub_A0_pos.ne'
    have hL : ‖pt (false, 5) - pt (false, 0)‖ ≠ 0 := norm_A5_sub_A0_pos.ne'
    field_simp
    linarith [norm_B2_eq_a_mul_norm_A5]
  unfold v0 unit
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  rw [hinv]
  have h1 : (pt (true, 2)) 1 = 1 := rfl
  have h2 : (pt (false, 0)) 1 = 0 := rfl
  have h3 : (pt (false, 5)) 1 = -a / 2 := rfl
  rw [h1, h2, h3]
  have hfactor : ‖pt (true, 2) - pt (false, 0)‖⁻¹ * (1 - 0) +
      a * ‖pt (true, 2) - pt (false, 0)‖⁻¹ * (-a / 2 - 0) =
      ‖pt (true, 2) - pt (false, 0)‖⁻¹ * (1 - a ^ 2 / 2) := by ring
  rw [hfactor, ha_sq]
  ring

lemma v0_coord_2_pos : 0 < v0 2 := by
  simp only [v0, unit, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, pt,
    mkE_2, ↓reduceIte, Bool.false_eq_true, sub_zero, sub_self, mul_zero, add_zero]
  exact mul_pos (inv_pos.mpr norm_B2_sub_A0_pos) hH_pos

lemma v0_ne_zero : v0 ≠ 0 := by
  intro h
  have h2 : v0 2 = 0 := by simp [h]
  linarith [v0_coord_2_pos]

lemma M_v0 : M v0 = v0 := by
  apply E_ext
  · simp
  · simp [v0_coord_1]
  · simp

/-! ### The two 16-vertex cycles and their finite combinatorics -/

/-- The 16-vertex cycle `A0, B2, B5, A7, A2, B4, B7, A1, A4, B6, B1, A3, A6, B0, B3, A5`. -/
def c1 (i : Fin 16) : Bool × ZMod 8 :=
  match i.val with
  | 0 => (false, 0)
  | 1 => (true, 2)
  | 2 => (true, 5)
  | 3 => (false, 7)
  | 4 => (false, 2)
  | 5 => (true, 4)
  | 6 => (true, 7)
  | 7 => (false, 1)
  | 8 => (false, 4)
  | 9 => (true, 6)
  | 10 => (true, 1)
  | 11 => (false, 3)
  | 12 => (false, 6)
  | 13 => (true, 0)
  | 14 => (true, 3)
  | _ => (false, 5)

/-- The involutive permutation mapping `c1` to its `xz`-plane mirror image `c2`. -/
def σFun (i : Fin 16) : Fin 16 :=
  if i.val % 2 = 0 then ⟨(16 - i.val) % 16, by omega⟩
  else ⟨(26 - i.val) % 16, by omega⟩

def σ : Equiv.Perm (Fin 16) where
  toFun := σFun
  invFun := σFun
  left_inv := by decide
  right_inv := by decide

lemma c1_injective : Function.Injective c1 := by decide

lemma c1_sigma (i : Fin 16) : c1 (σ i) = ((c1 i).1, -(c1 i).2) := by
  revert i; decide

lemma sigma_not_trivial : ¬ IsTrivialPerm σ := by
  unfold IsTrivialPerm
  decide

lemma next_prev_16 (i : Fin 16) : next (prev i) = i := by
  revert i; decide

lemma next_ne_self_16 (i : Fin 16) : next i ≠ i := by
  revert i; decide

/-- Combinatorial action of the prism isometry sending `(false, 0)` to `c1 i`. -/
def iso (i : Fin 16) (v : Bool × ZMod 8) : Bool × ZMod 8 :=
  (xor v.1 (c1 i).1, (if i.val % 2 = 1 then -v.2 else v.2) + (c1 i).2)

lemma iso_base (i : Fin 16) : iso i (false, 0) = c1 i := by
  revert i; decide

lemma iso_neighbors (i : Fin 16) :
    (iso i (false, 5) = c1 (prev i) ∧ iso i (true, 2) = c1 (next i)) ∨
    (iso i (false, 5) = c1 (next i) ∧ iso i (true, 2) = c1 (prev i)) := by
  revert i; decide

/-! ### Linking the combinatorial isometries to linear isometries of `ℝ^3` -/

/-- The geometric cycle `X : Fin 16 → ℝ^3`. -/
noncomputable def X (i : Fin 16) : E := pt (c1 i)

lemma X_comp_sigma : X ∘ σ = M ∘ X := by
  funext i
  simp only [Function.comp, X, c1_sigma, M_pt]

/-- The linear isometry `(if b then ZFlip else id) ∘ rot k`. -/
noncomputable def L_of (b : Bool) (k : ZMod 8) : E ≃ₗᵢ[ℝ] E :=
  (rot k).trans (if b then ZFlip else LinearIsometryEquiv.refl ℝ E)

/-- The linear part of the affine isometry sending `A_0` to `X i`. -/
noncomputable def L_iso (i : Fin 16) : E ≃ₗᵢ[ℝ] E :=
  (if i.val % 2 = 1 then M else LinearIsometryEquiv.refl ℝ E).trans (L_of (c1 i).1 (c1 i).2)

/-- The affine isometry sending `A_0` to `X i`. -/
noncomputable def Φ (i : Fin 16) (p : E) : E :=
  (if (c1 i).1 then S else id)
    (rot (c1 i).2 ((if i.val % 2 = 1 then M else LinearIsometryEquiv.refl ℝ E) p))

lemma Φ_pt (i : Fin 16) (v : Bool × ZMod 8) : Φ i (pt v) = pt (iso i v) := by
  unfold Φ iso
  split_ifs with hb hf hf
  · rw [M_pt, rot_pt, S_pt]
    simp [hb]
  · change S (rot (c1 i).2 (pt v)) = _
    rw [rot_pt, S_pt]
    simp [hb]
  · rw [M_pt, rot_pt]
    simp [hb]
  · change rot (c1 i).2 (pt v) = _
    rw [rot_pt]
    simp [hb]

lemma Φ_sub (i : Fin 16) (p q : E) : Φ i q - Φ i p = L_iso i (q - p) := by
  unfold Φ L_iso L_of
  cases hb : (c1 i).1
  · simp [map_sub]
  · simp [S_sub, map_sub]

lemma M_L_of (b : Bool) (k : ZMod 8) (v : E) :
    M (L_of b k v) = L_of b (-k) (M v) := by
  unfold L_of
  cases b
  · simp [M_rot]
  · simp [M_ZFlip, M_rot]

lemma L_iso_v0 (i : Fin 16) : L_iso i v0 = L_of (c1 i).1 (c1 i).2 v0 := by
  unfold L_iso
  split_ifs
  · simp [M_v0]
  · simp

/-- At every mirror `i`, the velocity difference equals `L_of (c1 i).1 (c1 i).2 v0`. -/
lemma velocity_sub_eq (i : Fin 16) :
    velocity X i - velocity X (prev i) = L_of (c1 i).1 (c1 i).2 v0 := by
  have hv_prev : -velocity X (prev i) = unit (X (prev i) - X i) := by
    rw [velocity_eq_unit, next_prev_16, ← unit_neg, neg_sub]
  have hdiff : velocity X i - velocity X (prev i) =
      unit (X (next i) - X i) + unit (X (prev i) - X i) := by
    rw [sub_eq_add_neg, hv_prev, velocity_eq_unit]
  rw [hdiff, ← L_iso_v0]
  have hbase : X i = Φ i (pt (false, 0)) := by
    simp [X, Φ_pt, iso_base]
  rcases iso_neighbors i with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hp : X (prev i) = Φ i (pt (false, 5)) := by simp [X, Φ_pt, h1]
    have hn : X (next i) = Φ i (pt (true, 2)) := by simp [X, Φ_pt, h2]
    rw [hbase, hp, hn, Φ_sub, Φ_sub, unit_map, unit_map, ← map_add]
    rfl
  · have hn : X (next i) = Φ i (pt (false, 5)) := by simp [X, Φ_pt, h1]
    have hp : X (prev i) = Φ i (pt (true, 2)) := by simp [X, Φ_pt, h2]
    rw [hbase, hp, hn, Φ_sub, Φ_sub, unit_map, unit_map, add_comm, ← map_add]
    rfl

lemma normal_X_eq (i : Fin 16) :
    normal X i = L_of (c1 i).1 (c1 i).2 (unit v0) := by
  change unit (velocity X i - velocity X (prev i)) = _
  rw [velocity_sub_eq, unit_map]

/-- Every mirror in `X` has the same constant reflection angle. -/
noncomputable def θ0 : ℝ :=
  Real.arccos (inner ℝ (unit (pt (true, 2) - pt (false, 0)))
    (unit (pt (false, 5) - pt (false, 0))))

lemma reflectionAngle_X_eq (i : Fin 16) : reflectionAngle X i = θ0 := by
  have hv_prev : -velocity X (prev i) = unit (X (prev i) - X i) := by
    rw [velocity_eq_unit, next_prev_16, ← unit_neg, neg_sub]
  have hinner : -inner ℝ (velocity X i) (velocity X (prev i)) =
      inner ℝ (unit (X (next i) - X i)) (unit (X (prev i) - X i)) := by
    rw [← inner_neg_right, hv_prev, velocity_eq_unit]
  unfold reflectionAngle θ0
  rw [hinner]
  have hbase : X i = Φ i (pt (false, 0)) := by
    simp [X, Φ_pt, iso_base]
  rcases iso_neighbors i with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hp : X (prev i) = Φ i (pt (false, 5)) := by simp [X, Φ_pt, h1]
    have hn : X (next i) = Φ i (pt (true, 2)) := by simp [X, Φ_pt, h2]
    rw [hbase, hp, hn, Φ_sub, Φ_sub, unit_map, unit_map, (L_iso i).inner_map_map]
  · have hn : X (next i) = Φ i (pt (false, 5)) := by simp [X, Φ_pt, h1]
    have hp : X (prev i) = Φ i (pt (true, 2)) := by simp [X, Φ_pt, h2]
    rw [hbase, hp, hn, Φ_sub, Φ_sub, unit_map, unit_map, (L_iso i).inner_map_map,
      real_inner_comm]

lemma X_injective : Function.Injective X :=
  pt_injective.comp c1_injective

lemma X_valid : IsValidCycle X := by
  refine ⟨X_injective, ?_, ?_⟩
  · intro j hEq
    have hsub : velocity X j - velocity X (prev j) = 0 := sub_eq_zero.mpr hEq
    rw [velocity_sub_eq] at hsub
    exact v0_ne_zero ((L_of (c1 j).1 (c1 j).2).injective (by simpa using hsub))
  · intro j m
    exact not_mem_openSegment_of_norm_sub_eq
      (pt_on_sphere (c1 j))
      (pt_on_sphere (c1 (next j)))
      (pt_on_sphere (c1 m))
      (fun h => (next_ne_self_16 j) (X_injective h.symm))

lemma X_sigma_valid : IsValidCycle (X ∘ σ) := by
  refine ⟨X_injective.comp σ.injective, ?_, ?_⟩
  · intro j hEq
    rw [X_comp_sigma, velocity_comp_isometry, velocity_comp_isometry] at hEq
    exact X_valid.2.1 j (M.injective hEq)
  · intro j m
    exact not_mem_openSegment_of_norm_sub_eq
      (pt_on_sphere (c1 (σ j)))
      (pt_on_sphere (c1 (σ (next j))))
      (pt_on_sphere (c1 (σ m)))
      (fun h => (next_ne_self_16 j) (σ.injective (X_injective h.symm)))

lemma normals_match (i : Fin 16) : normal (X ∘ σ) i = normal X (σ i) := by
  rw [X_comp_sigma, normal_comp_isometry, normal_X_eq, M_L_of, ← unit_map, M_v0,
    normal_X_eq, c1_sigma]

lemma angles_match (i : Fin 16) : reflectionAngle (X ∘ σ) i = reflectionAngle X (σ i) := by
  rw [X_comp_sigma, reflectionAngle_comp_isometry, reflectionAngle_X_eq, reflectionAngle_X_eq]

end OMA.P_mo_435493

theorem OMA.solution : type_of% @OMA.S_mo_435493.main :=
  ⟨16, OMA.P_mo_435493.X, OMA.P_mo_435493.σ,
    OMA.P_mo_435493.X_valid,
    OMA.P_mo_435493.X_sigma_valid,
    OMA.P_mo_435493.sigma_not_trivial,
    OMA.P_mo_435493.normals_match,
    OMA.P_mo_435493.angles_match⟩
