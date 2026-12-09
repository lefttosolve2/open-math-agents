import OMAStatements.S_mo_243941

open OMA.S_mo_243941

namespace OMA.P_mo_243941

lemma meanZeroProj_apply {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [Fintype X]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (ζ : PiLp 2 (fun _ : X => Y)) (x : X) :
    meanZeroProj 𝕜 X Y ζ x = ζ x - ((Fintype.card X : 𝕜)⁻¹) • ∑ s : X, ζ s := by
  simp [meanZeroProj]

lemma one_le_norm_meanZeroProj (𝕜 : Type*) [RCLike 𝕜] (X : Type*) [Fintype X]
    (Y : Type*) [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [Nontrivial Y]
    (hX : 2 ≤ Fintype.card X) :
    1 ≤ ‖meanZeroProj 𝕜 X Y‖ := by
  classical
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  obtain ⟨y, hy⟩ := exists_ne (0 : Y)
  let ζ : PiLp 2 (fun _ : X => Y) :=
    WithLp.toLp 2 (fun s : X => (if s = a then y else 0) + (if s = b then -y else 0))
  have hsum : ∑ s : X, ζ s = 0 := by
    simp [ζ, Finset.sum_add_distrib]
  have hfix : meanZeroProj 𝕜 X Y ζ = ζ := by
    ext s
    simp [meanZeroProj_apply, hsum]
  have hζ_ne : ζ ≠ 0 := by
    intro h0
    have ha : ζ a = 0 := by rw [h0]; rfl
    simp [ζ, hab] at ha
    exact hy ha
  have hpos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ_ne
  have hle : ‖ζ‖ ≤ ‖meanZeroProj 𝕜 X Y‖ * ‖ζ‖ := by
    simpa [hfix] using ContinuousLinearMap.le_opNorm (meanZeroProj 𝕜 X Y) ζ
  nlinarith

lemma norm_meanZeroProj_le_one_of_card_eq_two (𝕜 : Type*) [RCLike 𝕜] (X : Type*) [Fintype X]
    (Y : Type*) [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (hX : Fintype.card X = 2) :
    ‖meanZeroProj 𝕜 X Y‖ ≤ 1 := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ζ => ?_
  rw [one_mul]
  suffices hsq : ‖meanZeroProj 𝕜 X Y ζ‖ ^ 2 ≤ ‖ζ‖ ^ 2 by
    nlinarith [norm_nonneg (meanZeroProj 𝕜 X Y ζ), norm_nonneg ζ]
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  have hcard : (Finset.univ : Finset X).card = 2 := by simpa using hX
  obtain ⟨a, b, hab, huniv⟩ := Finset.card_eq_two.mp hcard
  have hsum : ∑ s : X, ζ s = ζ a + ζ b := by
    simp [huniv, hab]
  have h2ne : (2 : 𝕜) ≠ 0 := two_ne_zero
  have ha : meanZeroProj 𝕜 X Y ζ a = (2 : 𝕜)⁻¹ • (ζ a - ζ b) := by
    rw [meanZeroProj_apply, hX, Nat.cast_ofNat, hsum]
    have h1 : ζ a = (2 : 𝕜)⁻¹ • (ζ a + ζ a) := by
      rw [← two_smul 𝕜 (ζ a), smul_smul, inv_mul_cancel₀ h2ne, one_smul]
    conv_lhs => arg 1; rw [h1]
    rw [← smul_sub]
    congr 1
    abel
  have hb : meanZeroProj 𝕜 X Y ζ b = (2 : 𝕜)⁻¹ • (ζ b - ζ a) := by
    rw [meanZeroProj_apply, hX, Nat.cast_ofNat, hsum]
    have h1 : ζ b = (2 : 𝕜)⁻¹ • (ζ b + ζ b) := by
      rw [← two_smul 𝕜 (ζ b), smul_smul, inv_mul_cancel₀ h2ne, one_smul]
    conv_lhs => arg 1; rw [h1]
    rw [← smul_sub]
    congr 1
    abel
  have hnorm2 : ‖(2 : 𝕜)⁻¹‖ = (2 : ℝ)⁻¹ := by
    rw [norm_inv, ← RCLike.ofReal_ofNat 2, RCLike.norm_ofReal,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hna : ‖meanZeroProj 𝕜 X Y ζ a‖ = (2 : ℝ)⁻¹ * ‖ζ a - ζ b‖ := by
    rw [ha, norm_smul, hnorm2]
  have hnb : ‖meanZeroProj 𝕜 X Y ζ b‖ = (2 : ℝ)⁻¹ * ‖ζ a - ζ b‖ := by
    rw [hb, norm_smul, hnorm2, norm_sub_rev]
  have hL : ∑ s : X, ‖meanZeroProj 𝕜 X Y ζ s‖ ^ 2 =
      ‖meanZeroProj 𝕜 X Y ζ a‖ ^ 2 + ‖meanZeroProj 𝕜 X Y ζ b‖ ^ 2 := by
    simp [huniv, hab]
  have hR : ∑ s : X, ‖ζ s‖ ^ 2 = ‖ζ a‖ ^ 2 + ‖ζ b‖ ^ 2 := by
    simp [huniv, hab]
  rw [hL, hR, hna, hnb]
  have htri : ‖ζ a - ζ b‖ ≤ ‖ζ a‖ + ‖ζ b‖ := norm_sub_le (ζ a) (ζ b)
  nlinarith [norm_nonneg (ζ a), norm_nonneg (ζ b), norm_nonneg (ζ a - ζ b),
    sq_nonneg (‖ζ a‖ - ‖ζ b‖)]

lemma sum_norm_sq_sub_le {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [Fintype X]
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y]
    (f : X → Y) (c : Y) (hsum_zero : ∑ x : X, (f x - c) = 0) :
    ∑ x : X, ‖f x - c‖ ^ 2 ≤ ∑ x : X, ‖f x‖ ^ 2 := by
  have hexp : ∀ x : X,
      ‖f x‖ ^ 2 = ‖f x - c‖ ^ 2 + 2 * RCLike.re (inner 𝕜 (f x - c) c) + ‖c‖ ^ 2 := by
    intro x
    have hx : f x = (f x - c) + c := by abel
    conv_lhs => rw [hx]
    rw [norm_add_sq (𝕜 := 𝕜)]
  have htot : ∑ x : X, ‖f x‖ ^ 2 =
      (∑ x : X, ‖f x - c‖ ^ 2) +
      2 * RCLike.re (inner 𝕜 (∑ x : X, (f x - c)) c) +
      ∑ _x : X, ‖c‖ ^ 2 := by
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, ← map_sum, ← sum_inner]
  rw [hsum_zero, inner_zero_left, map_zero, mul_zero, add_zero] at htot
  have hnonneg : 0 ≤ ∑ _x : X, ‖c‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

lemma norm_meanZeroProj_le_one_of_inner (𝕜 : Type*) [RCLike 𝕜] (X : Type*) [Fintype X]
    (Y : Type*) [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (hI : InnerProductSpace 𝕜 Y) (hX : Fintype.card X ≠ 0) :
    ‖meanZeroProj 𝕜 X Y‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ζ => ?_
  rw [one_mul]
  suffices hsq : ‖meanZeroProj 𝕜 X Y ζ‖ ^ 2 ≤ ‖ζ‖ ^ 2 by
    nlinarith [norm_nonneg (meanZeroProj 𝕜 X Y ζ), norm_nonneg ζ]
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  set c : Y := ((Fintype.card X : 𝕜)⁻¹) • ∑ s : X, ζ s
  have hcard_ne : (Fintype.card X : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hX
  have hsum_zero : ∑ x : X, (ζ x - c) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul 𝕜]
    simp only [c, smul_smul, mul_inv_cancel₀ hcard_ne, one_smul, sub_self]
  have hq : ∀ x : X, meanZeroProj 𝕜 X Y ζ x = ζ x - c := fun x => meanZeroProj_apply ζ x
  simp_rw [hq]
  exact @sum_norm_sq_sub_le 𝕜 _ X _ Y _ hI (fun x => ζ x) c hsum_zero

lemma three_point_ineq (𝕜 : Type*) [RCLike 𝕜] (X : Type*) [Fintype X]
    (Y : Type*) [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (hX : 3 ≤ Fintype.card X) (hnorm : ‖meanZeroProj 𝕜 X Y‖ = 1)
    (y1 y2 y3 c : Y) (hy : y1 + y2 + y3 = 0) :
    ‖y1‖ ^ 2 + ‖y2‖ ^ 2 + ‖y3‖ ^ 2 ≤
      ‖y1 + c‖ ^ 2 + ‖y2 + c‖ ^ 2 + ‖y3 + c‖ ^ 2 + ((Fintype.card X : ℝ) - 3) * ‖c‖ ^ 2 := by
  classical
  have hpos1 : (Finset.univ : Finset X).Nonempty :=
    Finset.card_pos.mp (by simpa using (by omega : 0 < Fintype.card X))
  obtain ⟨p1, hp1⟩ := hpos1
  have hpos2 : ((Finset.univ : Finset X).erase p1).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hp1, Finset.card_univ]
    omega
  obtain ⟨p2, hp2⟩ := hpos2
  have h21 : p2 ≠ p1 := (Finset.mem_erase.mp hp2).1
  have h12 : p1 ≠ p2 := h21.symm
  have hpos3 : (((Finset.univ : Finset X).erase p1).erase p2).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hp2, Finset.card_erase_of_mem hp1,
      Finset.card_univ]
    omega
  obtain ⟨p3, hp3⟩ := hpos3
  have h32 : p3 ≠ p2 := (Finset.mem_erase.mp hp3).1
  have h31 : p3 ≠ p1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hp3).2).1
  have h13 : p1 ≠ p3 := h31.symm
  have h23 : p2 ≠ p3 := h32.symm
  let S : Finset X := {p1, p2, p3}
  have hScard : S.card = 3 := by
    simp [S, h12, h13, h23]
  let ζ : PiLp 2 (fun _ : X => Y) :=
    WithLp.toLp 2 (fun s : X =>
      (if s = p1 then y1 else 0) + (if s = p2 then y2 else 0) + (if s = p3 then y3 else 0))
  let η : PiLp 2 (fun _ : X => Y) :=
    WithLp.toLp 2 (fun s : X => ζ s + c)
  have hsumζ : ∑ s : X, ζ s = 0 := by
    simp [ζ, Finset.sum_add_distrib, hy]
  have hcard_ne : (Fintype.card X : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hQη : meanZeroProj 𝕜 X Y η = ζ := by
    ext s
    rw [meanZeroProj_apply]
    have hsumη : ∑ t : X, η t = (Fintype.card X : 𝕜) • c := by
      simp [η, Finset.sum_add_distrib, hsumζ, ← Nat.cast_smul_eq_nsmul 𝕜]
    rw [hsumη, smul_smul, inv_mul_cancel₀ hcard_ne, one_smul]
    simp [η]
  have hle : ‖ζ‖ ^ 2 ≤ ‖η‖ ^ 2 := by
    have h1 : ‖ζ‖ ≤ ‖η‖ := by
      have h2 := ContinuousLinearMap.le_opNorm (meanZeroProj 𝕜 X Y) η
      rw [hQη, hnorm, one_mul] at h2
      exact h2
    nlinarith [norm_nonneg ζ, norm_nonneg η]
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] at hle
  have hsplit : ∀ f : X → ℝ,
      ∑ s : X, f s = (∑ s ∈ S, f s) + ∑ s ∈ Finset.univ \ S, f s := fun f => by
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ S)]
  rw [hsplit (fun s => ‖ζ s‖ ^ 2), hsplit (fun s => ‖η s‖ ^ 2)] at hle
  have hζS : ∑ s ∈ S, ‖ζ s‖ ^ 2 = ‖y1‖ ^ 2 + ‖y2‖ ^ 2 + ‖y3‖ ^ 2 := by
    simp [S, ζ, h12, h13, h23, h21, h31, h32, add_assoc]
  have hηS : ∑ s ∈ S, ‖η s‖ ^ 2 = ‖y1 + c‖ ^ 2 + ‖y2 + c‖ ^ 2 + ‖y3 + c‖ ^ 2 := by
    simp [S, η, ζ, h12, h13, h23, h21, h31, h32, add_assoc]
  have hζRest : ∑ s ∈ Finset.univ \ S, ‖ζ s‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun s hs => ?_
    have hnot : s ∉ S := (Finset.mem_sdiff.mp hs).2
    have hs1 : s ≠ p1 := fun h => hnot (by simp [S, h])
    have hs2 : s ≠ p2 := fun h => hnot (by simp [S, h])
    have hs3 : s ≠ p3 := fun h => hnot (by simp [S, h])
    simp [ζ, hs1, hs2, hs3]
  have hηRest : ∑ s ∈ Finset.univ \ S, ‖η s‖ ^ 2 = ((Fintype.card X : ℝ) - 3) * ‖c‖ ^ 2 := by
    have hcongr : ∑ s ∈ Finset.univ \ S, ‖η s‖ ^ 2 = ∑ _s ∈ Finset.univ \ S, ‖c‖ ^ 2 := by
      refine Finset.sum_congr rfl fun s hs => ?_
      have hnot : s ∉ S := (Finset.mem_sdiff.mp hs).2
      have hs1 : s ≠ p1 := fun h => hnot (by simp [S, h])
      have hs2 : s ≠ p2 := fun h => hnot (by simp [S, h])
      have hs3 : s ≠ p3 := fun h => hnot (by simp [S, h])
      simp [η, ζ, hs1, hs2, hs3]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul,
      Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hScard]
    rw [Nat.cast_sub hX]
    norm_num
  linarith

lemma innerProductSpace_of_norm_meanZeroProj_eq_one (𝕜 : Type*) [RCLike 𝕜] (X : Type*) [Fintype X]
    (Y : Type*) [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (hX : 3 ≤ Fintype.card X) (hnorm : ‖meanZeroProj 𝕜 X Y‖ = 1) :
    Nonempty (InnerProductSpace 𝕜 Y) := by
  refine ⟨InnerProductSpace.ofNorm (𝕜 := 𝕜) fun x w => ?_⟩
  let h : ℝ → ℝ := fun r => ‖x + (r : 𝕜) • w‖ ^ 2 - r ^ 2 * ‖w‖ ^ 2
  have hsmul_sq : ∀ r : ℝ, ‖(r : 𝕜) • w‖ ^ 2 = r ^ 2 * ‖w‖ ^ 2 := fun r => by
    rw [norm_smul, RCLike.norm_ofReal, mul_pow, sq_abs]
  have hstep : ∀ u v t : ℝ,
      (h (u + t) - h u) - (h (v + t) - h v) ≤ (Fintype.card X : ℝ) * t ^ 2 * ‖w‖ ^ 2 := by
    intro u v t
    let y1 : Y := x + (v : 𝕜) • w
    let y2 : Y := ((u + t - v : ℝ) : 𝕜) • w
    let y3 : Y := -(x + ((u + t : ℝ) : 𝕜) • w)
    let c : Y := (t : 𝕜) • w
    have hy : y1 + y2 + y3 = 0 := by
      simp only [y1, y2, y3]
      push_cast
      module
    have hineq := three_point_ineq 𝕜 X Y hX hnorm y1 y2 y3 c hy
    have h1c : y1 + c = x + ((v + t : ℝ) : 𝕜) • w := by
      simp only [y1, c]
      push_cast
      module
    have h2c : y2 + c = ((u - v + 2 * t : ℝ) : 𝕜) • w := by
      simp only [y2, c]
      push_cast
      module
    have h3c : y3 + c = -(x + (u : 𝕜) • w) := by
      simp only [y3, c]
      push_cast
      module
    rw [h1c, h2c, h3c] at hineq
    simp only [y1, y2, y3, c, norm_neg, hsmul_sq] at hineq
    simp only [h]
    linarith
  have habs_step : ∀ u v t : ℝ,
      |(h (u + t) - h u) - (h (v + t) - h v)| ≤ (Fintype.card X : ℝ) * t ^ 2 * ‖w‖ ^ 2 := by
    intro u v t
    rw [abs_le]
    constructor
    · linarith [hstep v u t]
    · exact hstep u v t
  have hbound : ∀ k : ℕ, 0 < k →
      |(h 1 - h 0) - (h 0 - h (-1))| ≤ (Fintype.card X : ℝ) * ‖w‖ ^ 2 / (k : ℝ) := by
    intro k hk
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkpos
    let t : ℝ := (k : ℝ)⁻¹
    have htel1 : ∑ j ∈ Finset.range k,
        (h (((j + 1 : ℕ) : ℝ) * t) - h ((j : ℝ) * t)) = h 1 - h 0 := by
      rw [Finset.sum_range_sub (fun j : ℕ => h ((j : ℝ) * t))]
      simp [t, mul_inv_cancel₀ hkne]
    have htel2 : ∑ j ∈ Finset.range k,
        (h (-1 + ((j + 1 : ℕ) : ℝ) * t) - h (-1 + (j : ℝ) * t)) = h 0 - h (-1) := by
      rw [Finset.sum_range_sub (fun j : ℕ => h (-1 + (j : ℝ) * t))]
      simp [t, mul_inv_cancel₀ hkne]
    have hdiff : (h 1 - h 0) - (h 0 - h (-1)) =
        ∑ j ∈ Finset.range k,
          ((h (((j + 1 : ℕ) : ℝ) * t) - h ((j : ℝ) * t)) -
           (h (-1 + ((j + 1 : ℕ) : ℝ) * t) - h (-1 + (j : ℝ) * t))) := by
      rw [Finset.sum_sub_distrib, htel1, htel2]
    rw [hdiff]
    calc
      |∑ j ∈ Finset.range k,
          ((h (((j + 1 : ℕ) : ℝ) * t) - h ((j : ℝ) * t)) -
           (h (-1 + ((j + 1 : ℕ) : ℝ) * t) - h (-1 + (j : ℝ) * t)))|
        ≤ ∑ j ∈ Finset.range k,
          |(h (((j + 1 : ℕ) : ℝ) * t) - h ((j : ℝ) * t)) -
           (h (-1 + ((j + 1 : ℕ) : ℝ) * t) - h (-1 + (j : ℝ) * t))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range k, (Fintype.card X : ℝ) * t ^ 2 * ‖w‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hj1 : ((j + 1 : ℕ) : ℝ) * t = (j : ℝ) * t + t := by push_cast; ring
          rw [hj1, ← add_assoc]
          exact habs_step ((j : ℝ) * t) (-1 + (j : ℝ) * t) t
      _ = (Fintype.card X : ℝ) * ‖w‖ ^ 2 / (k : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          dsimp [t]
          field_simp
  have hzero : (h 1 - h 0) - (h 0 - h (-1)) = 0 := by
    by_contra hne
    set d : ℝ := |(h 1 - h 0) - (h 0 - h (-1))|
    have hd : 0 < d := abs_pos.mpr hne
    obtain ⟨k, hk⟩ := exists_nat_gt ((Fintype.card X : ℝ) * ‖w‖ ^ 2 / d)
    have hk1 : 0 < k + 1 := Nat.succ_pos k
    have hlt : (Fintype.card X : ℝ) * ‖w‖ ^ 2 / d < (k + 1 : ℕ) := by
      push_cast
      linarith
    have hbd := hbound (k + 1) hk1
    have hdiv : (Fintype.card X : ℝ) * ‖w‖ ^ 2 / ((k + 1 : ℕ) : ℝ) < d := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hk1)]
      rw [div_lt_iff₀ hd] at hlt
      linarith
    linarith
  have hh1 : h 1 = ‖x + w‖ ^ 2 - ‖w‖ ^ 2 := by
    simp [h]
  have hhm1 : h (-1) = ‖x - w‖ ^ 2 - ‖w‖ ^ 2 := by
    simp [h, sub_eq_add_neg]
  have hh0 : h 0 = ‖x‖ ^ 2 := by
    simp [h]
  rw [hh1, hhm1, hh0] at hzero
  nlinarith [sq ‖x + w‖, sq ‖x - w‖, sq ‖x‖, sq ‖w‖]

end OMA.P_mo_243941

theorem OMA.solution : type_of% @OMA.S_mo_243941.main := by
  intro 𝕜 _ X _ Y _ _ _ _
  constructor
  · intro hX
    exact le_antisymm
      (OMA.P_mo_243941.norm_meanZeroProj_le_one_of_card_eq_two 𝕜 X Y hX)
      (OMA.P_mo_243941.one_le_norm_meanZeroProj 𝕜 X Y (by omega))
  · intro hX
    constructor
    · intro hnorm
      exact OMA.P_mo_243941.innerProductSpace_of_norm_meanZeroProj_eq_one 𝕜 X Y hX hnorm
    · rintro ⟨hI⟩
      exact le_antisymm
        (OMA.P_mo_243941.norm_meanZeroProj_le_one_of_inner 𝕜 X Y hI (by omega))
        (OMA.P_mo_243941.one_le_norm_meanZeroProj 𝕜 X Y (by omega))
