import OMAReductions.R_Erdos982_erdos_982_R1_H2_R2

-- Step Erdos982.erdos_982.R1.H2.R2.H1: hypothesis H1 of reduction Erdos982.erdos_982.R1.H2.R2
-- Credit: @josephabickel

namespace Erdos982R1H2R2H1Proof

open EuclideanGeometry

private noncomputable def orient (a b c : ℝ²) : ℝ :=
  (a 0 - b 0) * (c 1 - b 1) - (a 1 - b 1) * (c 0 - b 0)

private lemma orient_rotate (a b c : ℝ²) : orient b c a = orient a b c := by
  unfold orient; ring

private lemma orient_eq_areaForm (a b c : ℝ²) :
    orient a b c =
      (positiveOrientation (R := ℝ) (M := ℝ²) (ι := Fin 2)).areaForm (a -ᵥ b) (c -ᵥ b) := by
  have h := triangle_area_eq_det a c b
  unfold triangle_area at h
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one,
    Matrix.head_cons, Matrix.tail_cons, Matrix.head_fin_const] at h
  unfold orient
  linarith

private lemma orient_pos_of_sign_one {a b c : ℝ²} (h : (∡ a b c).sign = 1) :
    0 < orient a b c := by
  have harea := orient_eq_areaForm a b c
  have hsign : (∡ a b c).sign = SignType.sign (orient a b c) := by
    rw [harea]
    unfold EuclideanGeometry.oangle Real.Angle.sign
    rw [E982C.areaForm_eq_mul_sin]
    set x := a -ᵥ b
    set y := c -ᵥ b
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    have hpos : 0 < ‖x‖ * ‖y‖ := mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)
    rw [sign_mul, sign_pos hpos, one_mul]
  rw [hsign] at h
  exact sign_eq_one_iff.mp h

private lemma orient_pos_of_ccw {n : ℕ} {p : Fin n → ℝ²} (hccw : IsCcwConvexPolygon p)
    {i j k : Fin n} (hij : i < j) (hjk : j < k) : 0 < orient (p i) (p j) (p k) :=
  orient_pos_of_sign_one (hccw hij hjk)

private lemma orient_next_pos {n : ℕ} [NeZero n] {p : Fin n → ℝ²}
    (hccw : IsCcwConvexPolygon p) (j k : Fin n)
    (hjnext : let jn : Fin n := ⟨(j.val + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩;
      k ≠ j ∧ k ≠ jn) :
    let jn : Fin n := ⟨(j.val + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩
    0 < orient (p j) (p jn) (p k) := by
  intro jn
  rcases hjnext with ⟨hkj, hkjn⟩
  by_cases hlast : j.val + 1 < n
  · have hjn_val : jn.val = j.val + 1 := Nat.mod_eq_of_lt hlast
    have hlt_jjn : j < jn := by simp [Fin.lt_def, hjn_val]
    by_cases hkj_lt : k < j
    · rw [orient_rotate (p k) (p j) (p jn)]
      exact orient_pos_of_ccw hccw hkj_lt hlt_jjn
    · have hjn_lt_k : jn < k := by
        have hk_gt : j.val < k.val := lt_of_le_of_ne (not_lt.mp hkj_lt) (fun h => hkj (Fin.ext h.symm))
        have hkne : k.val ≠ j.val + 1 := fun h => hkjn (Fin.ext (h.trans hjn_val.symm))
        simp only [Fin.lt_def, hjn_val]
        omega
      exact orient_pos_of_ccw hccw hlt_jjn hjn_lt_k
  · have hj_eq : j.val + 1 = n := by have := j.isLt; omega
    have hjn_val : jn.val = 0 := by simp [jn, hj_eq]
    have hjn_lt_k : jn < k := by
      have hkne : k.val ≠ 0 := fun h => hkjn (Fin.ext (h.trans hjn_val.symm))
      simp only [Fin.lt_def, hjn_val]
      omega
    have hk_lt_j : k < j := by
      have hkne : k.val ≠ j.val := fun h => hkj (Fin.ext h)
      have := k.isLt
      simp only [Fin.lt_def]
      omega
    rw [← orient_rotate (p j) (p jn) (p k)]
    exact orient_pos_of_ccw hccw hjn_lt_k hk_lt_j

private lemma not_convex_comb4 {n : ℕ} [NeZero n] {p : Fin n → ℝ²}
    (hp : Function.Injective p) (hccw : IsCcwConvexPolygon p) (hn : 2 ≤ n)
    {j i₁ i₂ i₃ i₄ : Fin n} (h1 : j ≠ i₁) (h2 : j ≠ i₂) (h3 : j ≠ i₃) (h4 : j ≠ i₄)
    {t₁ t₂ t₃ t₄ : ℝ} (ht1 : 0 ≤ t₁) (ht2 : 0 ≤ t₂) (ht3 : 0 ≤ t₃) (ht4 : 0 ≤ t₄)
    (hsum : t₁ + t₂ + t₃ + t₄ = 1)
    (heq : p j = t₁ • p i₁ + t₂ • p i₂ + t₃ • p i₃ + t₄ • p i₄) : False := by
  let jn : Fin n := ⟨(j.val + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩
  have hjn_ne : jn ≠ j := by
    intro h
    have hv : (j.val + 1) % n = j.val := congrArg Fin.val h
    by_cases hlt : j.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have hj_eq : j.val + 1 = n := by have := j.isLt; omega
      rw [hj_eq, Nat.mod_self] at hv; omega
  have haff : ∀ x : ℝ²,
      orient (p j) (p jn) (t₁ • p i₁ + t₂ • p i₂ + t₃ • p i₃ + t₄ • p i₄) =
      t₁ * orient (p j) (p jn) (p i₁) + t₂ * orient (p j) (p jn) (p i₂) +
      t₃ * orient (p j) (p jn) (p i₃) + t₄ * orient (p j) (p jn) (p i₄) := by
    intro _
    unfold orient
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination ((p j 0 - p jn 0) * p jn 1 - (p j 1 - p jn 1) * p jn 0) * hsum
  have h0 : orient (p j) (p jn) (p j) = 0 := by unfold orient; ring
  have hval : t₁ * orient (p j) (p jn) (p i₁) + t₂ * orient (p j) (p jn) (p i₂) +
      t₃ * orient (p j) (p jn) (p i₃) + t₄ * orient (p j) (p jn) (p i₄) = 0 := by
    have h := haff (p j)
    rw [← heq, h0] at h
    exact h.symm
  have hnonneg : ∀ k : Fin n, k ≠ j → 0 ≤ orient (p j) (p jn) (p k) := by
    intro k hkj
    by_cases hkn : k = jn
    · subst hkn; unfold orient; ring_nf; linarith
    · exact (orient_next_pos hccw j k ⟨hkj, hkn⟩).le
  have hn1 := hnonneg i₁ h1.symm
  have hn2 := hnonneg i₂ h2.symm
  have hn3 := hnonneg i₃ h3.symm
  have hn4 := hnonneg i₄ h4.symm
  have hz1 : t₁ * orient (p j) (p jn) (p i₁) = 0 := by nlinarith
  have hz2 : t₂ * orient (p j) (p jn) (p i₂) = 0 := by nlinarith
  have hz3 : t₃ * orient (p j) (p jn) (p i₃) = 0 := by nlinarith
  have hz4 : t₄ * orient (p j) (p jn) (p i₄) = 0 := by nlinarith
  have hkill : ∀ (k : Fin n) (t : ℝ), k ≠ j → t * orient (p j) (p jn) (p k) = 0 →
      t • p k = t • p jn := by
    intro k t hkj htz
    by_cases hkn : k = jn
    · rw [hkn]
    · have hpos := orient_next_pos hccw j k ⟨hkj, hkn⟩
      have ht0 : t = 0 := (mul_eq_zero.mp htz).resolve_right hpos.ne'
      simp [ht0]
  have heq_jn : p j = p jn := by
    rw [heq, hkill i₁ t₁ h1.symm hz1, hkill i₂ t₂ h2.symm hz2,
        hkill i₃ t₃ h3.symm hz3, hkill i₄ t₄ h4.symm hz4]
    rw [← add_smul, ← add_smul, ← add_smul, hsum, one_smul]
  exact hjn_ne (hp heq_jn.symm)

private noncomputable def sqDist (x y : ℝ²) : ℝ :=
  (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2

private lemma inner_R2_eq (x y : ℝ²) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, mul_comm]

private lemma sqDist_eq_dist_sq (x y : ℝ²) : sqDist x y = dist x y ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [sqDist, Fin.sum_univ_two, Real.dist_eq, sq_abs]

private lemma sqDist_eq_zero_iff (x y : ℝ²) : sqDist x y = 0 ↔ x = y := by
  rw [sqDist_eq_dist_sq, sq_eq_zero_iff, dist_eq_zero]

private lemma pythag_coords (u w v : ℝ²) (hperp : w 0 * u 0 + w 1 * u 1 = 0) :
    (v 0 ^ 2 + v 1 ^ 2) * ((u 0 ^ 2 + u 1 ^ 2) * (w 0 ^ 2 + w 1 ^ 2)) =
    (v 0 * u 0 + v 1 * u 1) ^ 2 * (w 0 ^ 2 + w 1 ^ 2) +
    (v 0 * w 0 + v 1 * w 1) ^ 2 * (u 0 ^ 2 + u 1 ^ 2) := by
  linear_combination -(2 * (v 0 * u 0 + v 1 * u 1) * (v 0 * w 0 + v 1 * w 1) -
    (v 0 ^ 2 + v 1 ^ 2) * (w 0 * u 0 + w 1 * u 1)) * hperp

private lemma half_inj {n : ℕ} [NeZero n] (p : Fin n → ℝ²)
    (hp : Function.Injective p) (hccw : IsCcwConvexPolygon p)
    (a b : Fin n) (hab : a ≠ b) (hdiam : ∀ i j, dist (p i) (p j) ≤ dist (p a) (p b))
    (w : ℝ²) (C : Finset (Fin n)) (hperp : inner ℝ w (p b - p a) = 0)
    (hCpos : ∀ j ∈ C, 0 < inner ℝ w (p j - p a))
    (jtop : Fin n) (hjtop : jtop ∈ C)
    (hmax : ∀ j ∈ C, inner ℝ w (p j - p a) ≤ inner ℝ w (p jtop - p a)) :
    Set.InjOn (fun j => dist (p a) (p j))
      (C.filter (fun j => inner ℝ (p j - p a) (p b - p a) ≤ inner ℝ (p jtop - p a) (p b - p a)) : Set (Fin n)) := by
  have hn : 2 ≤ n := by
    have hlt1 := a.isLt; have hlt2 := b.isLt
    have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
    omega
  set u : ℝ² := p b - p a
  have hperp' : w 0 * u 0 + w 1 * u 1 = 0 := by simpa [u, inner_R2_eq] using hperp
  set U : ℝ := u 0 ^ 2 + u 1 ^ 2
  set W : ℝ := w 0 ^ 2 + w 1 ^ 2
  have hUpos : 0 < U := by
    have hne : p b ≠ p a := fun h => hab (hp h).symm
    have hsq : sqDist (p b) (p a) = U := by simp [sqDist, U, u]
    rw [← hsq, sqDist_eq_dist_sq]
    exact sq_pos_of_pos (dist_pos.mpr hne)
  have hWpos : 0 < W := by
    have hpos_top : 0 < inner ℝ w (p jtop - p a) := hCpos jtop hjtop
    have hwne : w ≠ 0 := by intro h; simp [h] at hpos_top
    have hsq : sqDist w 0 = W := by simp [sqDist, W]
    rw [← hsq, sqDist_eq_dist_sq]
    exact sq_pos_of_pos (dist_pos.mpr hwne)
  let cx : ℝ² → ℝ := fun v => (v 0 - p a 0) * u 0 + (v 1 - p a 1) * u 1
  let cy : ℝ² → ℝ := fun v => (v 0 - p a 0) * w 0 + (v 1 - p a 1) * w 1
  have hcx_inner : ∀ v : ℝ², cx v = inner ℝ (v - p a) u := by
    intro v; simp [cx, inner_R2_eq]
  have hcy_inner : ∀ v : ℝ², cy v = inner ℝ w (v - p a) := by
    intro v; simp [cy, inner_R2_eq, mul_comm]
  have hd2a : ∀ v : ℝ², sqDist (p a) v * (U * W) = (cx v) ^ 2 * W + (cy v) ^ 2 * U := by
    intro v
    have h := pythag_coords u w (v - p a) hperp'
    have hsq : sqDist (p a) v = (v - p a) 0 ^ 2 + (v - p a) 1 ^ 2 := by
      simp only [sqDist, PiLp.sub_apply]; ring
    rw [hsq]
    simpa [U, W, cx, cy] using h
  have hd2b : ∀ v : ℝ², sqDist (p b) v * (U * W) = (U - cx v) ^ 2 * W + (cy v) ^ 2 * U := by
    intro v
    have h := pythag_coords u w (v - p b) hperp'
    have hsq : sqDist (p b) v = (v - p b) 0 ^ 2 + (v - p b) 1 ^ 2 := by
      simp only [sqDist, PiLp.sub_apply]; ring
    have hx : (v - p b) 0 * u 0 + (v - p b) 1 * u 1 = -(U - cx v) := by
      simp only [PiLp.sub_apply, U, cx, u]; ring
    have hy : (v - p b) 0 * w 0 + (v - p b) 1 * w 1 = cy v := by
      simp only [PiLp.sub_apply, cy, u] at hperp' ⊢; linarith
    rw [hsq, h, hx, hy, neg_sq]
  have hvec_eq : ∀ v₁ v₂ : ℝ², cx v₁ = cx v₂ → cy v₁ = cy v₂ → v₁ = v₂ := by
    intro v₁ v₂ h1 h2
    have h := pythag_coords u w (v₁ - v₂) hperp'
    have hx : (v₁ - v₂) 0 * u 0 + (v₁ - v₂) 1 * u 1 = 0 := by
      simp only [cx] at h1; simp only [PiLp.sub_apply]; linarith
    have hy : (v₁ - v₂) 0 * w 0 + (v₁ - v₂) 1 * w 1 = 0 := by
      simp only [cy] at h2; simp only [PiLp.sub_apply]; linarith
    rw [hx, hy] at h
    have hsq : sqDist v₁ v₂ = (v₁ - v₂) 0 ^ 2 + (v₁ - v₂) 1 ^ 2 := by
      simp only [sqDist, PiLp.sub_apply]
    have hzero : sqDist v₁ v₂ * (U * W) = 0 := by rw [hsq]; linarith
    have h0 : sqDist v₁ v₂ = 0 := (mul_eq_zero.mp hzero).resolve_right (mul_pos hUpos hWpos).ne'
    exact (sqDist_eq_zero_iff v₁ v₂).mp h0
  have hcx_bounds : ∀ j ∈ C, 0 < cx (p j) ∧ cx (p j) < U := by
    intro j hj
    have hypos : 0 < cy (p j) := by rw [hcy_inner]; exact hCpos j hj
    have hda_le : sqDist (p a) (p j) ≤ U := by
      have h1 := hdiam a j
      have h2 : dist (p a) (p b) ^ 2 = U := by
        rw [← sqDist_eq_dist_sq]; simp [sqDist, U, u]; ring
      rw [sqDist_eq_dist_sq, ← h2]
      exact pow_le_pow_left₀ dist_nonneg h1 2
    have hdb_le : sqDist (p b) (p j) ≤ U := by
      have h1 := hdiam b j
      have h2 : dist (p a) (p b) ^ 2 = U := by
        rw [← sqDist_eq_dist_sq]; simp [sqDist, U, u]; ring
      rw [sqDist_eq_dist_sq, ← h2]
      exact pow_le_pow_left₀ dist_nonneg h1 2
    have ha_eq := hd2a (p j)
    have hb_eq := hd2b (p j)
    have hya : 0 < cy (p j) ^ 2 * U := mul_pos (sq_pos_of_pos hypos) hUpos
    have h1 : cx (p j) ^ 2 < U ^ 2 := by
      have hmul : cx (p j) ^ 2 * W < U ^ 2 * W := by
        have hle : sqDist (p a) (p j) * (U * W) ≤ U * (U * W) :=
          mul_le_mul_of_nonneg_right hda_le (mul_pos hUpos hWpos).le
        linarith only [ha_eq, hle, hya]
      exact lt_of_mul_lt_mul_right hmul hWpos.le
    have h2 : (U - cx (p j)) ^ 2 < U ^ 2 := by
      have hmul : (U - cx (p j)) ^ 2 * W < U ^ 2 * W := by
        have hle : sqDist (p b) (p j) * (U * W) ≤ U * (U * W) :=
          mul_le_mul_of_nonneg_right hdb_le (mul_pos hUpos hWpos).le
        linarith only [hb_eq, hle, hya]
      exact lt_of_mul_lt_mul_right hmul hWpos.le
    constructor
    · nlinarith only [h2, hUpos]
    · nlinarith only [h1, hUpos]
  have hmain : ∀ j₁ j₂ : Fin n, j₁ ∈ C → j₂ ∈ C → j₁ ≠ j₂ →
      cx (p j₁) ≤ cx (p j₂) → cx (p j₂) ≤ cx (p jtop) →
      dist (p a) (p j₁) = dist (p a) (p j₂) → False := by
    intro j₁ j₂ hj1 hj2 hne hx12 hx2t hdist
    have hsq : sqDist (p a) (p j₁) = sqDist (p a) (p j₂) := by
      rw [sqDist_eq_dist_sq, sqDist_eq_dist_sq, hdist]
    have h1 := hd2a (p j₁)
    have h2 := hd2a (p j₂)
    have hy1pos : 0 < cy (p j₁) := by rw [hcy_inner]; exact hCpos j₁ hj1
    have hy2pos : 0 < cy (p j₂) := by rw [hcy_inner]; exact hCpos j₂ hj2
    have hytpos : 0 < cy (p jtop) := by rw [hcy_inner]; exact hCpos jtop hjtop
    have hx1b := hcx_bounds j₁ hj1
    have hx2b := hcx_bounds j₂ hj2
    have hy2_le_y1 : cy (p j₂) ≤ cy (p j₁) := by
      have hxsq : cx (p j₁) ^ 2 ≤ cx (p j₂) ^ 2 := by nlinarith only [hx12, hx1b.1]
      have hmul : cy (p j₂) ^ 2 * U ≤ cy (p j₁) ^ 2 * U := by
        have hxeq' : cx (p j₁) ^ 2 * W ≤ cx (p j₂) ^ 2 * W :=
          mul_le_mul_of_nonneg_right hxsq hWpos.le
        rw [hsq] at h1
        linarith only [h1, h2, hxeq']
      have hsq_le : cy (p j₂) ^ 2 ≤ cy (p j₁) ^ 2 := le_of_mul_le_mul_right hmul hUpos
      nlinarith only [hsq_le, hy1pos, hy2pos]
    have hy1_le_yt : cy (p j₁) ≤ cy (p jtop) := by
      rw [hcy_inner, hcy_inner]; exact hmax j₁ hj1
    have hj2_ne_a : j₂ ≠ a := by
      intro h; subst h; simp [cy] at hy2pos
    have hj2_ne_b : j₂ ≠ b := by
      intro h; subst h; simp [cy, u] at hperp' hy2pos; linarith
    have hj2_ne_top : j₂ ≠ jtop := by
      intro h; subst h
      have hyeq : cy (p j₁) = cy (p j₂) := le_antisymm hy1_le_yt hy2_le_y1
      have hxeq : cx (p j₁) = cx (p j₂) := by
        rw [hsq] at h1
        have hmul : cx (p j₁) ^ 2 * W = cx (p j₂) ^ 2 * W := by rw [hyeq] at h1; linarith only [h1, h2]
        have hxsq : cx (p j₁) ^ 2 = cx (p j₂) ^ 2 := mul_right_cancel₀ hWpos.ne' hmul
        nlinarith only [hxsq, hx1b.1, hx2b.1]
      exact hne (hp (hvec_eq (p j₁) (p j₂) hxeq hyeq))
    -- Build convex combination p j₂ = w_a • p a + w_b • p b + w_1 • p j₁ + w_t • p jtop
    let t : ℝ := if h : cx (p jtop) = cx (p j₁) then 0 else (cx (p j₂) - cx (p j₁)) / (cx (p jtop) - cx (p j₁))
    have ht0 : 0 ≤ t := by
      dsimp only [t]; split_ifs with h
      · exact le_rfl
      · exact div_nonneg (sub_nonneg.mpr hx12) (sub_nonneg.mpr (le_trans hx12 hx2t))
    have ht1 : t ≤ 1 := by
      dsimp only [t]; split_ifs with h
      · norm_num
      · have hpos : 0 < cx (p jtop) - cx (p j₁) :=
          sub_pos.mpr (lt_of_le_of_ne (le_trans hx12 hx2t) (Ne.symm h))
        rw [div_le_one hpos]
        exact sub_le_sub_right hx2t _
    have ht_cx : (1 - t) * cx (p j₁) + t * cx (p jtop) = cx (p j₂) := by
      dsimp only [t]; split_ifs with h
      · linarith only [h, hx12, hx2t]
      · have hne' : cx (p jtop) - cx (p j₁) ≠ 0 := sub_ne_zero.mpr h
        field_simp [hne']; ring
    set yR : ℝ := (1 - t) * cy (p j₁) + t * cy (p jtop)
    have hyR_ge : cy (p j₂) ≤ yR := by
      have : cy (p j₁) ≤ yR := by nlinarith only [ht0, hy1_le_yt]
      linarith only [this, hy2_le_y1]
    have hyR_pos : 0 < yR := lt_of_lt_of_le hy2pos hyR_ge
    let s : ℝ := cx (p j₂) / U
    have hs0 : 0 ≤ s := div_nonneg hx2b.1.le hUpos.le
    have hs1 : s ≤ 1 := (div_le_one hUpos).mpr hx2b.2.le
    let lam : ℝ := cy (p j₂) / yR
    have hlam0 : 0 ≤ lam := div_nonneg hy2pos.le hyR_pos.le
    have hlam1 : lam ≤ 1 := (div_le_one hyR_pos).mpr hyR_ge
    let wa : ℝ := (1 - lam) * (1 - s)
    let wb : ℝ := (1 - lam) * s
    let w1 : ℝ := lam * (1 - t)
    let wt : ℝ := lam * t
    have hwa : 0 ≤ wa := mul_nonneg (sub_nonneg.mpr hlam1) (sub_nonneg.mpr hs1)
    have hwb : 0 ≤ wb := mul_nonneg (sub_nonneg.mpr hlam1) hs0
    have hw1 : 0 ≤ w1 := mul_nonneg hlam0 (sub_nonneg.mpr ht1)
    have hwt : 0 ≤ wt := mul_nonneg hlam0 ht0
    have hwsum : wa + wb + w1 + wt = 1 := by dsimp only [wa, wb, w1, wt]; ring
    set Q : ℝ² := wa • p a + wb • p b + w1 • p j₁ + wt • p jtop
    have hcx_a : cx (p a) = 0 := by simp [cx]
    have hcx_b : cx (p b) = U := by simp [cx, U, u]; ring
    have hcy_a : cy (p a) = 0 := by simp [cy]
    have hcy_b : cy (p b) = 0 := by
      have : cy (p b) = w 0 * u 0 + w 1 * u 1 := by simp [cy, u]; ring
      rw [this, hperp']
    have hcx_Q : cx Q = cx (p j₂) := by
      have hlin : cx Q = wa * cx (p a) + wb * cx (p b) + w1 * cx (p j₁) + wt * cx (p jtop) := by
        simp only [cx, Q, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination (p a 0 * u 0 + p a 1 * u 1) * hwsum
      rw [hlin, hcx_a, hcx_b]
      have hsU : s * U = cx (p j₂) := div_mul_cancel₀ _ hUpos.ne'
      calc wa * 0 + wb * U + w1 * cx (p j₁) + wt * cx (p jtop)
          = (1 - lam) * (s * U) + lam * ((1 - t) * cx (p j₁) + t * cx (p jtop)) := by
            dsimp only [wa, wb, w1, wt]; ring
        _ = (1 - lam) * cx (p j₂) + lam * cx (p j₂) := by rw [hsU, ht_cx]
        _ = cx (p j₂) := by ring
    have hcy_Q : cy Q = cy (p j₂) := by
      have hlin : cy Q = wa * cy (p a) + wb * cy (p b) + w1 * cy (p j₁) + wt * cy (p jtop) := by
        simp only [cy, Q, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination (p a 0 * w 0 + p a 1 * w 1) * hwsum
      rw [hlin, hcy_a, hcy_b]
      have hlamy : lam * yR = cy (p j₂) := div_mul_cancel₀ _ hyR_pos.ne'
      calc wa * 0 + wb * 0 + w1 * cy (p j₁) + wt * cy (p jtop)
          = lam * yR := by dsimp only [w1, wt, yR]; ring
        _ = cy (p j₂) := hlamy
    have hpj2_eq : p j₂ = Q := hvec_eq (p j₂) Q hcx_Q.symm hcy_Q.symm
    exact not_convex_comb4 hp hccw hn hj2_ne_a hj2_ne_b hne.symm hj2_ne_top
      hwa hwb hw1 hwt hwsum hpj2_eq
  intro j₁ hj1 j₂ hj2 hdist
  simp only [Finset.mem_coe, Finset.mem_filter] at hj1 hj2
  by_contra hne
  have h1 : cx (p j₁) ≤ cx (p jtop) := by simpa [hcx_inner] using hj1.2
  have h2 : cx (p j₂) ≤ cx (p jtop) := by simpa [hcx_inner] using hj2.2
  rcases le_total (cx (p j₁)) (cx (p j₂)) with hle | hle
  · exact hmain j₁ j₂ hj1.1 hj2.1 hne hle h2 hdist
  · exact hmain j₂ j₁ hj2.1 hj1.1 (Ne.symm hne) hle h1 hdist.symm

theorem erdos982_H1 : OMA.R_Erdos982_erdos_982_R1_H2_R2.H1 := by
  classical
  intro n _ p hp hccw a b hab hdiam w C hperp hCne hCpos
  obtain ⟨jtop, hjtop, hmax⟩ := Finset.exists_max_image C (fun j => inner ℝ w (p j - p a)) hCne
  let CL := C.filter (fun j => inner ℝ (p j - p a) (p b - p a) ≤ inner ℝ (p jtop - p a) (p b - p a))
  let CR := C.filter (fun j => inner ℝ (p j - p b) (p a - p b) ≤ inner ℝ (p jtop - p b) (p a - p b))
  have hCL_inj : Set.InjOn (fun j => dist (p a) (p j)) (CL : Set (Fin n)) :=
    half_inj p hp hccw a b hab hdiam w C hperp hCpos jtop hjtop hmax
  have hperp_ba : inner ℝ w (p a - p b) = 0 := by
    rw [show p a - p b = -(p b - p a) by abel, inner_neg_right, hperp, neg_zero]
  have hshift : ∀ j : Fin n, inner ℝ w (p j - p b) = inner ℝ w (p j - p a) := by
    intro j
    rw [show p j - p b = (p j - p a) - (p b - p a) by abel, inner_sub_right, hperp, sub_zero]
  have hCpos_b : ∀ j ∈ C, 0 < inner ℝ w (p j - p b) := fun j hj => by
    rw [hshift j]; exact hCpos j hj
  have hmax_b : ∀ j ∈ C, inner ℝ w (p j - p b) ≤ inner ℝ w (p jtop - p b) := fun j hj => by
    rw [hshift j, hshift jtop]; exact hmax j hj
  have hdiam_ba : ∀ i j, dist (p i) (p j) ≤ dist (p b) (p a) := fun i j => by
    rw [dist_comm (p b) (p a)]; exact hdiam i j
  have hCR_inj : Set.InjOn (fun j => dist (p b) (p j)) (CR : Set (Fin n)) :=
    half_inj p hp hccw b a hab.symm hdiam_ba w C hperp_ba hCpos_b jtop hjtop hmax_b
  have hCL_sub : CL ⊆ C := Finset.filter_subset _ C
  have hCR_sub : CR ⊆ C := Finset.filter_subset _ C
  have hcard_L : CL.card ≤ (C.image (fun j => dist (p a) (p j))).card := by
    rw [← Finset.card_image_of_injOn hCL_inj]
    exact Finset.card_le_card (Finset.image_subset_image hCL_sub)
  have hcard_R : CR.card ≤ (C.image (fun j => dist (p b) (p j))).card := by
    rw [← Finset.card_image_of_injOn hCR_inj]
    exact Finset.card_le_card (Finset.image_subset_image hCR_sub)
  have hunion : CL ∪ CR = C := by
    ext j
    simp only [CL, CR, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hj
      have hsum_eq : inner ℝ (p j - p a) (p b - p a) + inner ℝ (p j - p b) (p a - p b) =
          inner ℝ (p b - p a) (p b - p a) := by
        rw [show p a - p b = -(p b - p a) by abel, inner_neg_right, ← sub_eq_add_neg,
            ← inner_sub_left, show (p j - p a) - (p j - p b) = p b - p a by abel]
      have hsum_top : inner ℝ (p jtop - p a) (p b - p a) + inner ℝ (p jtop - p b) (p a - p b) =
          inner ℝ (p b - p a) (p b - p a) := by
        rw [show p a - p b = -(p b - p a) by abel, inner_neg_right, ← sub_eq_add_neg,
            ← inner_sub_left, show (p jtop - p a) - (p jtop - p b) = p b - p a by abel]
      rcases le_total (inner ℝ (p j - p a) (p b - p a)) (inner ℝ (p jtop - p a) (p b - p a)) with h | h
      · exact Or.inl ⟨hj, h⟩
      · exact Or.inr ⟨hj, by linarith⟩
  have hjtop_inter : jtop ∈ CL ∩ CR := by
    simp [CL, CR, hjtop]
  have hinter_pos : 1 ≤ (CL ∩ CR).card := Finset.one_le_card.mpr ⟨jtop, hjtop_inter⟩
  have hcard_ui := Finset.card_union_add_card_inter CL CR
  rw [hunion] at hcard_ui
  omega

end Erdos982R1H2R2H1Proof

theorem OMA.solution : OMA.R_Erdos982_erdos_982_R1_H2_R2.H1 :=
  Erdos982R1H2R2H1Proof.erdos982_H1
