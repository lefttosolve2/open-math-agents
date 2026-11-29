import OMAStatements.S_oeis_a357196

open OMA.S_oeis_a357196

namespace OMA.A357196Proof

/-!
### Part 1: Invertible linear transformation to integer hexagon vertices

Under the invertible linear map `affMap (x, y) = (x - y / √3, 2 * y / √3)`, the unit-circle
regular hexagon vertices map to `(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)`.
-/

private noncomputable def affMap (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 - p.2 / Real.sqrt 3, 2 * p.2 / Real.sqrt 3)

private noncomputable def affInv (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1 + q.2 / 2, q.2 * Real.sqrt 3 / 2)

private lemma sqrt3_ne_zero : Real.sqrt 3 ≠ 0 := by
  positivity

private lemma affInv_affMap (p : ℝ × ℝ) : affInv (affMap p) = p := by
  unfold affInv affMap
  have hs := sqrt3_ne_zero
  ext
  · field_simp [hs]; ring
  · field_simp [hs]

private lemma affMap_affInv (q : ℝ × ℝ) : affMap (affInv q) = q := by
  unfold affInv affMap
  have hs := sqrt3_ne_zero
  ext
  · field_simp [hs]; ring
  · field_simp [hs]

private lemma affMap_injective : Function.Injective affMap :=
  Function.LeftInverse.injective affInv_affMap

private lemma affMap_lerp2 (t : ℝ) (p q : ℝ × ℝ) :
    affMap (lerp2 t p q) = lerp2 t (affMap p) (affMap q) := by
  unfold affMap lerp2
  have hs := sqrt3_ne_zero
  ext
  · field_simp [hs]; ring
  · field_simp [hs]

private def affV : Fin 6 → ℝ × ℝ
  | ⟨0, _⟩ => (1, 0)
  | ⟨1, _⟩ => (0, 1)
  | ⟨2, _⟩ => (-1, 1)
  | ⟨3, _⟩ => (-1, 0)
  | ⟨4, _⟩ => (0, -1)
  | ⟨5, _⟩ => (1, -1)

private lemma hexVertex_mod6 (i : ℕ) : hexVertex (i % 6) = hexVertex i := by
  unfold hexVertex
  have hdiv : (i : ℝ) = ((i % 6 : ℕ) : ℝ) + 6 * ((i / 6 : ℕ) : ℝ) := by
    have h := (Nat.mod_add_div i 6).symm
    exact_mod_cast h
  have harg : 2 * Real.pi * (i : ℝ) / 6 =
      2 * Real.pi * ((i % 6 : ℕ) : ℝ) / 6 + ((i / 6 : ℕ) : ℝ) * (2 * Real.pi) := by
    rw [hdiv]; ring
  rw [harg, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

private lemma affMap_hexVertex (i : ℕ) : affMap (hexVertex i) = affV ⟨i % 6, Nat.mod_lt i (by decide)⟩ := by
  rw [← hexVertex_mod6 i]
  suffices h : ∀ m : ℕ, (hlt : m < 6) → affMap (hexVertex m) = affV ⟨m, hlt⟩ from
    h (i % 6) (Nat.mod_lt i (by decide))
  intro m hlt
  have hs := sqrt3_ne_zero
  have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · unfold affMap hexVertex affV
    simp only [Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, Real.sin_zero]
    ext <;> ring
  · unfold affMap hexVertex affV
    have harg : 2 * Real.pi * ((1 : ℕ) : ℝ) / 6 = Real.pi / 3 := by push_cast; ring
    rw [harg, Real.cos_pi_div_three, Real.sin_pi_div_three]
    ext <;> field_simp [hs] <;> ring
  · unfold affMap hexVertex affV
    have harg : 2 * Real.pi * ((2 : ℕ) : ℝ) / 6 = Real.pi - Real.pi / 3 := by push_cast; ring
    rw [harg, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
    ext <;> field_simp [hs] <;> ring
  · unfold affMap hexVertex affV
    have harg : 2 * Real.pi * ((3 : ℕ) : ℝ) / 6 = Real.pi := by push_cast; ring
    rw [harg, Real.cos_pi, Real.sin_pi]
    ext <;> ring
  · unfold affMap hexVertex affV
    have harg : 2 * Real.pi * ((4 : ℕ) : ℝ) / 6 = Real.pi / 3 + Real.pi := by push_cast; ring
    rw [harg, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
    ext
    · field_simp [hs]; ring
    · field_simp [hs]
  · unfold affMap hexVertex affV
    have harg : 2 * Real.pi * ((5 : ℕ) : ℝ) / 6 = 2 * Real.pi - Real.pi / 3 := by push_cast; ring
    rw [harg, Real.cos_two_pi_sub, Real.sin_two_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
    ext <;> field_simp [hs] <;> ring

private noncomputable def affDiv (n : ℕ) (j : Fin n) (i : Fin 6) : ℝ × ℝ :=
  lerp2 (((j.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) (affV i) (affV (i + 1))

private def OnAffSeg (n : ℕ) (s : SegId n) (q : ℝ × ℝ) : Prop :=
  ∃ u : ℝ, 0 < u ∧ u < 1 ∧ q = lerp2 u (affDiv n s.1 s.2) (affDiv n s.1 (s.2 + 1))

private lemma fin6_add_one_val (i : Fin 6) : (i + 1 : Fin 6) = ⟨(i.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩ := by
  fin_cases i <;> rfl

private lemma affMap_divPoint (n : ℕ) (j : Fin n) (i : Fin 6) :
    affMap (divPoint n (j.1 + 1) i.1) = affDiv n j i := by
  unfold divPoint affDiv
  rw [affMap_lerp2, affMap_hexVertex, affMap_hexVertex]
  have h1 : (⟨i.1 % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = i := by
    ext; exact Nat.mod_eq_of_lt i.2
  rw [h1, ← fin6_add_one_val]

private lemma affMap_divPoint_succ (n : ℕ) (j : Fin n) (i : Fin 6) :
    affMap (divPoint n (j.1 + 1) (i.1 + 1)) = affDiv n j (i + 1) := by
  unfold divPoint affDiv
  rw [affMap_lerp2, affMap_hexVertex, affMap_hexVertex]
  have h1 : (⟨(i.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = i + 1 := (fin6_add_one_val i).symm
  have h2 : (⟨(i.1 + 1 + 1) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = i + 1 + 1 := by
    fin_cases i <;> rfl
  rw [h1, h2]

private lemma onInternalSeg_iff_onAffSeg (n : ℕ) (s : SegId n) (p : ℝ × ℝ) :
    OnInternalSeg n (s.1.1 + 1) s.2.1 p ↔ OnAffSeg n s (affMap p) := by
  constructor
  · rintro ⟨u, hu0, hu1, rfl⟩
    refine ⟨u, hu0, hu1, ?_⟩
    rw [affMap_lerp2, affMap_divPoint, affMap_divPoint_succ]
  · rintro ⟨u, hu0, hu1, hq⟩
    refine ⟨u, hu0, hu1, ?_⟩
    apply affMap_injective
    rw [hq, affMap_lerp2, affMap_divPoint, affMap_divPoint_succ]

/-! ### Part 2: Exact 6-fold rotational symmetry in affine coordinates -/

private def rot6 (q : ℝ × ℝ) : ℝ × ℝ := (-q.2, q.1 + q.2)
private def rot6Inv (q : ℝ × ℝ) : ℝ × ℝ := (q.1 + q.2, -q.1)

private lemma rot6Inv_rot6 (q : ℝ × ℝ) : rot6Inv (rot6 q) = q := by
  unfold rot6Inv rot6; ext <;> ring

private lemma rot6_rot6Inv (q : ℝ × ℝ) : rot6 (rot6Inv q) = q := by
  unfold rot6Inv rot6; ext <;> ring

private lemma rot6_injective : Function.Injective rot6 :=
  Function.LeftInverse.injective rot6Inv_rot6

private lemma rot6_lerp2 (t : ℝ) (p q : ℝ × ℝ) :
    rot6 (lerp2 t p q) = lerp2 t (rot6 p) (rot6 q) := by
  unfold rot6 lerp2; ext <;> ring

private lemma rot6_affV (i : Fin 6) : rot6 (affV i) = affV (i + 1) := by
  fin_cases i <;> simp [rot6, affV]

private lemma rot6_affDiv (n : ℕ) (j : Fin n) (i : Fin 6) :
    rot6 (affDiv n j i) = affDiv n j (i + 1) := by
  unfold affDiv
  rw [rot6_lerp2, rot6_affV, rot6_affV]

private lemma onAffSeg_rot6_iff (n : ℕ) (j : Fin n) (i : Fin 6) (q : ℝ × ℝ) :
    OnAffSeg n (j, i + 1) (rot6 q) ↔ OnAffSeg n (j, i) q := by
  constructor
  · rintro ⟨u, hu0, hu1, hq⟩
    refine ⟨u, hu0, hu1, ?_⟩
    apply rot6_injective
    rw [hq, rot6_lerp2, rot6_affDiv, rot6_affDiv]
  · rintro ⟨u, hu0, hu1, rfl⟩
    refine ⟨u, hu0, hu1, ?_⟩
    rw [rot6_lerp2, rot6_affDiv, rot6_affDiv]

private lemma onAffSeg_rot6_iter_iff (n : ℕ) (k : ℕ) (j : Fin n) (i : Fin 6) (q : ℝ × ℝ) :
    OnAffSeg n (j, i + Fin.ofNat 6 k) (rot6^[k] q) ↔ OnAffSeg n (j, i) q := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hadd : i + Fin.ofNat 6 (k + 1) = (i + Fin.ofNat 6 k) + 1 := by
      ext
      simp only [Fin.val_add, Fin.val_ofNat, Fin.val_one]
      omega
    rw [hadd, onAffSeg_rot6_iff, ih]

/-! ### Part 3: Exact pairwise intersection characterization -/

private def SegsCross {n : ℕ} (s1 s2 : SegId n) : Prop :=
  (s1.2 = s2.2 ∧ s1.1 ≠ s2.1) ∨
  (s2.2 = s1.2 + 1 ∧ s2.1 < s1.1) ∨
  (s1.2 = s2.2 + 1 ∧ s1.1 < s2.1)

private instance {n : ℕ} (s1 s2 : SegId n) : Decidable (SegsCross s1 s2) := by
  unfold SegsCross; infer_instance

private lemma segsCross_symm {n : ℕ} {s1 s2 : SegId n} : SegsCross s1 s2 ↔ SegsCross s2 s1 := by
  unfold SegsCross
  constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr (Or.inr ⟨h1, h2⟩)
  · exact Or.inr (Or.inl ⟨h1, h2⟩)
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr (Or.inr ⟨h1, h2⟩)
  · exact Or.inr (Or.inl ⟨h1, h2⟩)

private lemma segsCross_ne {n : ℕ} {s1 s2 : SegId n} (h : SegsCross s1 s2) : s1 ≠ s2 := by
  intro heq; subst heq
  rcases s1 with ⟨j1, i1⟩
  rcases h with ⟨_, hne⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
  · exact hne rfl
  · dsimp only at h1; exact absurd h1 (by fin_cases i1 <;> decide)
  · dsimp only at h1; exact absurd h1 (by fin_cases i1 <;> decide)

private lemma segsCross_rot6 {n : ℕ} (j1 j2 : Fin n) (i1 i2 : Fin 6) (k : ℕ) :
    SegsCross (j1, i1 + Fin.ofNat 6 k) (j2, i2 + Fin.ofNat 6 k) ↔ SegsCross (j1, i1) (j2, i2) := by
  unfold SegsCross
  simp only [add_left_inj]
  have h1 : i2 + Fin.ofNat 6 k = i1 + Fin.ofNat 6 k + 1 ↔ i2 = i1 + 1 := by
    constructor <;> intro h
    · exact add_right_cancel (by rw [h, add_right_comm])
    · rw [h, add_right_comm]
  have h2 : i1 + Fin.ofNat 6 k = i2 + Fin.ofNat 6 k + 1 ↔ i1 = i2 + 1 := by
    constructor <;> intro h
    · exact add_right_cancel (by rw [h, add_right_comm])
    · rw [h, add_right_comm]
  rw [h1, h2]

private lemma t_bounds {n : ℕ} (j : Fin n) :
    0 < ((j.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ∧
    ((j.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) < 1 := by
  constructor
  · positivity
  · rw [div_lt_one (by positivity)]
    exact_mod_cast (show j.1 + 1 < n + 1 by omega)

private lemma affSeg0_eq {n : ℕ} (j : Fin n) (u : ℝ) :
    lerp2 u (affDiv n j 0) (affDiv n j (0 + 1)) =
      let t := ((j.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)
      (1 - t - u, t + (1 - t) * u) := by
  unfold affDiv lerp2
  have h1 : (1 : Fin 6) + 1 = 2 := by decide
  rw [zero_add, h1]
  simp only [affV]
  ext <;> ring

private lemma affSeg1_eq {n : ℕ} (j : Fin n) (u : ℝ) :
    lerp2 u (affDiv n j 1) (affDiv n j (1 + 1)) =
      let t := ((j.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)
      (-t - (1 - t) * u, 1 - t * u) := by
  unfold affDiv lerp2
  have h1 : (1 : Fin 6) + 1 = 2 := by decide
  have h2 : (2 : Fin 6) + 1 = 3 := by decide
  rw [h1, h2]
  simp only [affV]
  ext <;> ring

private lemma affSeg2_eq {n : ℕ} (j : Fin n) (u : ℝ) :
    lerp2 u (affDiv n j 2) (affDiv n j (2 + 1)) =
      let t := ((j.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)
      (-1 + t * u, 1 - t - u) := by
  unfold affDiv lerp2
  have h1 : (2 : Fin 6) + 1 = 3 := by decide
  have h2 : (3 : Fin 6) + 1 = 4 := by decide
  rw [h1, h2]
  simp only [affV]
  ext <;> ring

private lemma affSeg3_eq {n : ℕ} (j : Fin n) (u : ℝ) :
    lerp2 u (affDiv n j 3) (affDiv n j (3 + 1)) =
      let t := ((j.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)
      (-1 + t + u, -t - (1 - t) * u) := by
  unfold affDiv lerp2
  have h1 : (3 : Fin 6) + 1 = 4 := by decide
  have h2 : (4 : Fin 6) + 1 = 5 := by decide
  rw [h1, h2]
  simp only [affV]
  ext <;> ring

private lemma affSeg4_eq {n : ℕ} (j : Fin n) (u : ℝ) :
    lerp2 u (affDiv n j 4) (affDiv n j (4 + 1)) =
      let t := ((j.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)
      (t + (1 - t) * u, -1 + t * u) := by
  unfold affDiv lerp2
  have h1 : (4 : Fin 6) + 1 = 5 := by decide
  have h2 : (5 : Fin 6) + 1 = 0 := by decide
  rw [h1, h2]
  simp only [affV]
  ext <;> ring

private lemma cross_0_0 {n : ℕ} (j1 j2 : Fin n) (hne : j1 ≠ j2) :
    ∃! q : ℝ × ℝ, OnAffSeg n (j1, 0) q ∧ OnAffSeg n (j2, 0) q := by
  set t1 := ((j1.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)
  set t2 := ((j2.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)
  have ⟨ht1_pos, ht1_lt⟩ := t_bounds j1
  have ⟨ht2_pos, ht2_lt⟩ := t_bounds j2
  have htne : t1 ≠ t2 := by
    intro h
    have hden : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have heq : ((j1.1 + 1 : ℕ) : ℝ) = ((j2.1 + 1 : ℕ) : ℝ) := (div_left_inj' hden).mp h
    have hnat : j1.1 + 1 = j2.1 + 1 := by exact_mod_cast heq
    exact hne (Fin.ext (by omega))
  refine ⟨(1 - t1 - t2, t1 + t2 - t1 * t2), ?_, ?_⟩
  · constructor
    · refine ⟨t2, ht2_pos, ht2_lt, ?_⟩
      rw [affSeg0_eq]; ext <;> ring
    · refine ⟨t1, ht1_pos, ht1_lt, ?_⟩
      rw [affSeg0_eq]; ext <;> ring
  · rintro q ⟨⟨u1, _, _, hq1⟩, ⟨u2, _, _, hq2⟩⟩
    rw [affSeg0_eq] at hq1 hq2
    have hx : 1 - t1 - u1 = 1 - t2 - u2 := by
      have := congrArg Prod.fst (hq1.symm.trans hq2); exact this
    have hy : t1 + (1 - t1) * u1 = t2 + (1 - t2) * u2 := by
      have := congrArg Prod.snd (hq1.symm.trans hq2); exact this
    have hu1 : u1 = t2 := by
      have hdiff : (t1 - t2) * (u1 - t2) = 0 := by
        linear_combination -(1 - t2) * hx - hy
      have := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr htne)
      linarith
    rw [hq1, hu1]; ext <;> ring

private lemma cross_0_1_iff {n : ℕ} (j1 j2 : Fin n) :
    (∃ q : ℝ × ℝ, OnAffSeg n (j1, 0) q ∧ OnAffSeg n (j2, 1) q) ↔ j2 < j1 := by
  set t1 := ((j1.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)
  set t2 := ((j2.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)
  have ⟨ht1_pos, ht1_lt⟩ := t_bounds j1
  have ⟨ht2_pos, ht2_lt⟩ := t_bounds j2
  set D := 1 - t1 + t1 * t2
  have hD_pos : 0 < D := by nlinarith
  constructor
  · rintro ⟨q, ⟨u1, hu1_pos, hu1_lt, hq1⟩, ⟨u2, hu2_pos, hu2_lt, hq2⟩⟩
    rw [affSeg0_eq] at hq1
    rw [affSeg1_eq] at hq2
    have hx : 1 - t1 - u1 = -t2 - (1 - t2) * u2 := congrArg Prod.fst (hq1.symm.trans hq2)
    have hy : t1 + (1 - t1) * u1 = 1 - t2 * u2 := congrArg Prod.snd (hq1.symm.trans hq2)
    have hkey : D * (1 - u1) = t2 * (t1 - t2) := by
      dsimp only [D]
      linear_combination t2 * hx - (1 - t2) * hy
    have hgt : t2 < t1 := by nlinarith
    have hden : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hnat : ((j2.1 + 1 : ℕ) : ℝ) < ((j1.1 + 1 : ℕ) : ℝ) := by
      rwa [div_lt_div_iff_of_pos_right hden] at hgt
    have : j2.1 + 1 < j1.1 + 1 := by exact_mod_cast hnat
    exact Fin.mk_lt_mk.mpr (by omega)
  · intro hlt
    have ht_lt : t2 < t1 := by
      dsimp only [t1, t2]
      rw [div_lt_div_iff_of_pos_right (by positivity)]
      exact_mod_cast (show j2.1 + 1 < j1.1 + 1 by omega)
    set u1 := (1 - t1 + t2 ^ 2) / D
    set u2 := (1 - t1) * (t1 - t2) / D
    have hu1_pos : 0 < u1 := div_pos (by nlinarith) hD_pos
    have hu1_lt : u1 < 1 := by
      dsimp only [u1]; rw [div_lt_one hD_pos]; dsimp only [D]; nlinarith
    have hu2_pos : 0 < u2 := div_pos (by nlinarith) hD_pos
    have hu2_lt : u2 < 1 := by
      dsimp only [u2]; rw [div_lt_one hD_pos]; dsimp only [D]; nlinarith
    refine ⟨lerp2 u1 (affDiv n j1 0) (affDiv n j1 (0 + 1)),
      ⟨u1, hu1_pos, hu1_lt, rfl⟩, ⟨u2, hu2_pos, hu2_lt, ?_⟩⟩
    rw [affSeg0_eq, affSeg1_eq]
    change (1 - t1 - u1, t1 + (1 - t1) * u1) = (-t2 - (1 - t2) * u2, 1 - t2 * u2)
    have hD_ne : 1 - t1 + t1 * t2 ≠ 0 := ne_of_gt hD_pos
    dsimp only [u1, u2, D]
    ext <;> field_simp [hD_ne] <;> ring

private lemma cross_0_1_unique {n : ℕ} (j1 j2 : Fin n) {q1 q2 : ℝ × ℝ}
    (h1a : OnAffSeg n (j1, 0) q1) (h1b : OnAffSeg n (j2, 1) q1)
    (h2a : OnAffSeg n (j1, 0) q2) (h2b : OnAffSeg n (j2, 1) q2) : q1 = q2 := by
  set t1 := ((j1.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)
  set t2 := ((j2.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)
  have ⟨ht1_pos, ht1_lt⟩ := t_bounds j1
  have ⟨ht2_pos, ht2_lt⟩ := t_bounds j2
  set D := 1 - t1 + t1 * t2
  have hD_pos : 0 < D := by nlinarith
  rcases h1a with ⟨u1, _, _, hq1a⟩
  rcases h1b with ⟨v1, _, _, hq1b⟩
  rcases h2a with ⟨u2, _, _, hq2a⟩
  rcases h2b with ⟨v2, _, _, hq2b⟩
  rw [affSeg0_eq] at hq1a hq2a
  rw [affSeg1_eq] at hq1b hq2b
  have h1x : 1 - t1 - u1 = -t2 - (1 - t2) * v1 := congrArg Prod.fst (hq1a.symm.trans hq1b)
  have h1y : t1 + (1 - t1) * u1 = 1 - t2 * v1 := congrArg Prod.snd (hq1a.symm.trans hq1b)
  have h2x : 1 - t1 - u2 = -t2 - (1 - t2) * v2 := congrArg Prod.fst (hq2a.symm.trans hq2b)
  have h2y : t1 + (1 - t1) * u2 = 1 - t2 * v2 := congrArg Prod.snd (hq2a.symm.trans hq2b)
  have hk1 : D * (1 - u1) = t2 * (t1 - t2) := by
    dsimp only [D]; linear_combination t2 * h1x - (1 - t2) * h1y
  have hk2 : D * (1 - u2) = t2 * (t1 - t2) := by
    dsimp only [D]; linear_combination t2 * h2x - (1 - t2) * h2y
  have hu : u1 = u2 := by nlinarith
  rw [hq1a, hq2a, hu]

private lemma disjoint_0_2 {n : ℕ} (j1 j2 : Fin n) (q : ℝ × ℝ)
    (h1 : OnAffSeg n (j1, 0) q) (h2 : OnAffSeg n (j2, 2) q) : False := by
  set t1 := ((j1.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)
  set t2 := ((j2.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)
  have ⟨ht1_pos, ht1_lt⟩ := t_bounds j1
  have ⟨ht2_pos, ht2_lt⟩ := t_bounds j2
  rcases h1 with ⟨u1, hu1_pos, hu1_lt, hq1⟩
  rcases h2 with ⟨u2, hu2_pos, hu2_lt, hq2⟩
  rw [affSeg0_eq] at hq1
  rw [affSeg2_eq] at hq2
  have hgt : 1 < 2 * q.2 + q.1 := by
    rw [hq1]; dsimp only; nlinarith
  have hlt : 2 * q.2 + q.1 < 1 := by
    rw [hq2]; dsimp only; nlinarith
  linarith

private lemma disjoint_0_3 {n : ℕ} (j1 j2 : Fin n) (q : ℝ × ℝ)
    (h1 : OnAffSeg n (j1, 0) q) (h2 : OnAffSeg n (j2, 3) q) : False := by
  set t1 := ((j1.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)
  set t2 := ((j2.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)
  have ⟨ht1_pos, ht1_lt⟩ := t_bounds j1
  have ⟨ht2_pos, ht2_lt⟩ := t_bounds j2
  rcases h1 with ⟨u1, hu1_pos, hu1_lt, hq1⟩
  rcases h2 with ⟨u2, hu2_pos, hu2_lt, hq2⟩
  rw [affSeg0_eq] at hq1
  rw [affSeg3_eq] at hq2
  have hpos : 0 < q.2 := by rw [hq1]; dsimp only; nlinarith
  have hneg : q.2 < 0 := by rw [hq2]; dsimp only; nlinarith
  linarith

private lemma disjoint_0_4 {n : ℕ} (j1 j2 : Fin n) (q : ℝ × ℝ)
    (h1 : OnAffSeg n (j1, 0) q) (h2 : OnAffSeg n (j2, 4) q) : False := by
  set t1 := ((j1.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)
  set t2 := ((j2.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)
  have ⟨ht1_pos, ht1_lt⟩ := t_bounds j1
  have ⟨ht2_pos, ht2_lt⟩ := t_bounds j2
  rcases h1 with ⟨u1, hu1_pos, hu1_lt, hq1⟩
  rcases h2 with ⟨u2, hu2_pos, hu2_lt, hq2⟩
  rw [affSeg0_eq] at hq1
  rw [affSeg4_eq] at hq2
  have hpos : 0 < q.2 := by rw [hq1]; dsimp only; nlinarith
  have hneg : q.2 < 0 := by rw [hq2]; dsimp only; nlinarith
  linarith

private lemma segsCross_iff_exists_unique {n : ℕ} (s1 s2 : SegId n) (hne : s1 ≠ s2) :
    (SegsCross s1 s2 → ∃! q : ℝ × ℝ, OnAffSeg n s1 q ∧ OnAffSeg n s2 q) ∧
    ((∃ q : ℝ × ℝ, OnAffSeg n s1 q ∧ OnAffSeg n s2 q) → SegsCross s1 s2) := by
  rcases s1 with ⟨j1, i1⟩
  rcases s2 with ⟨j2, i2⟩
  -- Rotate by k = (6 - i1.1) % 6 so i1 maps to 0
  set k : ℕ := (6 - i1.1) % 6
  have hi1_rot : i1 + Fin.ofNat 6 k = 0 := by
    dsimp only [k]; fin_cases i1 <;> decide
  set d0 : Fin 6 := i2 + Fin.ofNat 6 k
  have hrot_cross : SegsCross (j1, i1) (j2, i2) ↔ SegsCross (j1, 0) (j2, d0) := by
    rw [← segsCross_rot6 j1 j2 i1 i2 k, hi1_rot]
  have hrot_bij : Function.Bijective (rot6^[k]) :=
    Function.Bijective.iterate ⟨rot6_injective, Function.RightInverse.surjective rot6_rot6Inv⟩ k
  have hrot_pt : ∀ q : ℝ × ℝ,
      (OnAffSeg n (j1, i1) q ∧ OnAffSeg n (j2, i2) q) ↔
      (OnAffSeg n (j1, 0) (rot6^[k] q) ∧ OnAffSeg n (j2, d0) (rot6^[k] q)) := by
    intro q
    rw [← onAffSeg_rot6_iter_iff n k j1 i1 q, ← onAffSeg_rot6_iter_iff n k j2 i2 q, hi1_rot]
  have hgoal_0 : ∀ d : Fin 6, (d = 0 → j1 ≠ j2) →
      (SegsCross (j1, 0) (j2, d) → ∃! q : ℝ × ℝ, OnAffSeg n (j1, 0) q ∧ OnAffSeg n (j2, d) q) ∧
      ((∃ q : ℝ × ℝ, OnAffSeg n (j1, 0) q ∧ OnAffSeg n (j2, d) q) → SegsCross (j1, 0) (j2, d)) := by
    intro d hd0
    fin_cases d <;> dsimp only
    · -- d = 0
      have hjne : j1 ≠ j2 := hd0 rfl
      constructor
      · intro _; exact cross_0_0 j1 j2 hjne
      · intro _; exact Or.inl ⟨rfl, hjne⟩
    · -- d = 1
      constructor
      · intro hc
        have hlt : j2 < j1 := by
          rcases hc with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
          · dsimp only at h; exact absurd h (by decide)
          · exact h
          · dsimp only at h; exact absurd h (by decide)
        rcases (cross_0_1_iff j1 j2).mpr hlt with ⟨q, hq1, hq2⟩
        exact ⟨q, ⟨hq1, hq2⟩, fun q' ⟨hq1', hq2'⟩ => cross_0_1_unique j1 j2 hq1' hq2' hq1 hq2⟩
      · intro hex
        exact Or.inr (Or.inl ⟨rfl, (cross_0_1_iff j1 j2).mp hex⟩)
    · -- d = 2
      constructor
      · intro hc; exfalso
        rcases hc with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> (dsimp only at h; exact absurd h (by decide))
      · rintro ⟨q, hq1, hq2⟩; exact absurd (disjoint_0_2 j1 j2 q hq1 hq2) id
    · -- d = 3
      constructor
      · intro hc; exfalso
        rcases hc with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> (dsimp only at h; exact absurd h (by decide))
      · rintro ⟨q, hq1, hq2⟩; exact absurd (disjoint_0_3 j1 j2 q hq1 hq2) id
    · -- d = 4
      constructor
      · intro hc; exfalso
        rcases hc with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> (dsimp only at h; exact absurd h (by decide))
      · rintro ⟨q, hq1, hq2⟩; exact absurd (disjoint_0_4 j1 j2 q hq1 hq2) id
    · -- d = 5: rotate once more by rot6 to map (0, 5) to (1, 0)
      have h51 : (5 : Fin 6) + 1 = 0 := by decide
      constructor
      · intro hc
        have hlt : j1 < j2 := by
          rcases hc with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
          · dsimp only at h; exact absurd h (by decide)
          · dsimp only at h; exact absurd h (by decide)
          · exact h
        rcases (cross_0_1_iff j2 j1).mpr hlt with ⟨r, hr2, hr1⟩
        refine ⟨rot6Inv r, ?_, ?_⟩
        · constructor
          · rw [← onAffSeg_rot6_iff n j1 0, rot6_rot6Inv]; exact hr1
          · change OnAffSeg n (j2, 5) (rot6Inv r)
            rw [← onAffSeg_rot6_iff n j2 5, h51, rot6_rot6Inv]; exact hr2
        · intro q' ⟨hq1', hq2'⟩
          apply rot6_injective
          rw [rot6_rot6Inv]
          have h1' : OnAffSeg n (j1, 1) (rot6 q') := (onAffSeg_rot6_iff n j1 0 q').mpr hq1'
          have h2' : OnAffSeg n (j2, 0) (rot6 q') := by
            have := (onAffSeg_rot6_iff n j2 5 q').mpr hq2'; rwa [h51] at this
          exact cross_0_1_unique j2 j1 h2' h1' hr2 hr1
      · rintro ⟨q, hq1, hq2⟩
        have h1' : OnAffSeg n (j1, 1) (rot6 q) := (onAffSeg_rot6_iff n j1 0 q).mpr hq1
        have h2' : OnAffSeg n (j2, 0) (rot6 q) := by
          have := (onAffSeg_rot6_iff n j2 5 q).mpr hq2; rwa [h51] at this
        have hlt : j1 < j2 := (cross_0_1_iff j2 j1).mp ⟨rot6 q, h2', h1'⟩
        exact Or.inr (Or.inr ⟨by dsimp only; decide, hlt⟩)
  have hd0_ne : d0 = 0 → j1 ≠ j2 := by
    intro hd h; apply hne; ext
    · exact congrArg Fin.val h
    · have : i2 + Fin.ofNat 6 k = i1 + Fin.ofNat 6 k := by rw [hi1_rot]; exact hd
      exact congrArg Fin.val (add_right_cancel this).symm
  have hgoal := hgoal_0 d0 hd0_ne
  constructor
  · intro hc
    rcases hgoal.1 (hrot_cross.mp hc) with ⟨r, hr, huniq⟩
    rcases hrot_bij.2 r with ⟨q, hqr⟩
    refine ⟨q, (hrot_pt q).mpr (hqr.symm ▸ hr), ?_⟩
    intro q' hq'
    apply hrot_bij.1
    rw [hqr]
    exact huniq (rot6^[k] q') ((hrot_pt q').mp hq')
  · rintro ⟨q, hq⟩
    exact hrot_cross.mpr (hgoal.2 ⟨rot6^[k] q, (hrot_pt q).mp hq⟩)

/-! ### Part 4: Exact counting of crossings, edges, vertices, and regions -/

private lemma card_crossSet (n : ℕ) (s1 : SegId n) :
    (Finset.univ.filter (fun s2 : SegId n => SegsCross s1 s2)).card = 2 * (n - 1) := by
  rcases s1 with ⟨j1, i1⟩
  have hsplit : Finset.univ.filter (fun s2 : SegId n => SegsCross (j1, i1) s2) =
      (Finset.univ.filter (fun s2 : SegId n => s2.2 = i1 ∧ s2.1 ≠ j1)) ∪
      (Finset.univ.filter (fun s2 : SegId n => s2.2 = i1 + 1 ∧ s2.1 < j1)) ∪
      (Finset.univ.filter (fun s2 : SegId n => i1 = s2.2 + 1 ∧ j1 < s2.1)) := by
    ext ⟨j2, i2⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    unfold SegsCross
    dsimp only
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl (Or.inl ⟨h1.symm, h2.symm⟩)
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr ⟨h1, h2⟩
    · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩)
      · exact Or.inl ⟨h1.symm, h2.symm⟩
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
  have hdisj12 : Disjoint
      (Finset.univ.filter (fun s2 : SegId n => s2.2 = i1 ∧ s2.1 ≠ j1))
      (Finset.univ.filter (fun s2 : SegId n => s2.2 = i1 + 1 ∧ s2.1 < j1)) := by
    rw [Finset.disjoint_left]
    intro s2 h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have : i1 = i1 + 1 := h1.1.symm.trans h2.1
    fin_cases i1 <;> exact absurd this (by decide)
  have hdisj12_3 : Disjoint
      ((Finset.univ.filter (fun s2 : SegId n => s2.2 = i1 ∧ s2.1 ≠ j1)) ∪
       (Finset.univ.filter (fun s2 : SegId n => s2.2 = i1 + 1 ∧ s2.1 < j1)))
      (Finset.univ.filter (fun s2 : SegId n => i1 = s2.2 + 1 ∧ j1 < s2.1)) := by
    rw [Finset.disjoint_left]
    rintro ⟨j2, i2⟩ h12 h3
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h12 h3
    rcases h12 with ⟨heq, _⟩ | ⟨heq, _⟩
    · have : i2 = i2 + 1 := heq.trans h3.1
      fin_cases i2 <;> exact absurd this (by decide)
    · have : i2 = i2 + 1 + 1 := by rw [← h3.1]; exact heq
      fin_cases i2 <;> exact absurd this (by decide)
  rw [hsplit, Finset.card_union_of_disjoint hdisj12_3, Finset.card_union_of_disjoint hdisj12]
  have hc1 : (Finset.univ.filter (fun s2 : SegId n => s2.2 = i1 ∧ s2.1 ≠ j1)).card = n - 1 := by
    have hbij : (Finset.univ.filter (fun s2 : SegId n => s2.2 = i1 ∧ s2.1 ≠ j1)).card =
        (Finset.univ.filter (fun j2 : Fin n => j2 ≠ j1)).card := by
      apply Finset.card_bij (fun s _ => s.1)
      · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; exact hs.2
      · intro a ha b hb hab
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact Prod.ext hab (ha.1.trans hb.1.symm)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨(j, i1), by simp [hj], rfl⟩
    rw [hbij]
    have herase : Finset.univ.filter (fun j2 : Fin n => j2 ≠ j1) = Finset.univ.erase j1 := by
      ext j; simp
    rw [herase, Finset.card_erase_of_mem (Finset.mem_univ j1), Finset.card_fin]
  have hc2 : (Finset.univ.filter (fun s2 : SegId n => s2.2 = i1 + 1 ∧ s2.1 < j1)).card = j1.1 := by
    have hbij : (Finset.univ.filter (fun s2 : SegId n => s2.2 = i1 + 1 ∧ s2.1 < j1)).card =
        (Finset.univ.filter (fun j2 : Fin n => j2.1 < j1.1)).card := by
      apply Finset.card_bij (fun s _ => s.1)
      · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; exact hs.2
      · intro a ha b hb hab
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact Prod.ext hab (ha.1.trans hb.1.symm)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨(j, i1 + 1), by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hj, rfl⟩
    rw [hbij]
    have hrange : (Finset.univ.filter (fun j2 : Fin n => j2.1 < j1.1)).card = (Finset.range j1.1).card := by
      apply Finset.card_bij (fun j _ => j.1)
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact Finset.mem_range.mpr hj
      · intro a _ b _ hab; exact Fin.ext hab
      · intro m hm
        have hmlt : m < j1.1 := Finset.mem_range.mp hm
        exact ⟨⟨m, lt_trans hmlt j1.2⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hmlt, rfl⟩
    rw [hrange, Finset.card_range]
  have hc3 : (Finset.univ.filter (fun s2 : SegId n => i1 = s2.2 + 1 ∧ j1 < s2.1)).card = n - 1 - j1.1 := by
    have hbij : (Finset.univ.filter (fun s2 : SegId n => i1 = s2.2 + 1 ∧ j1 < s2.1)).card =
        (Finset.univ.filter (fun j2 : Fin n => j1.1 < j2.1)).card := by
      apply Finset.card_bij (fun s _ => s.1)
      · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; exact hs.2
      · intro a ha b hb hab
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        have hi : a.2 = b.2 := add_right_cancel (ha.1.symm.trans hb.1)
        exact Prod.ext hab hi
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨(j, i1 - 1), by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨(sub_add_cancel i1 1).symm, hj⟩, rfl⟩
    rw [hbij]
    have hpart : (Finset.univ.filter (fun j2 : Fin n => j2.1 < j1.1)).card +
        (Finset.univ.filter (fun j2 : Fin n => j1.1 < j2.1)).card = n - 1 := by
      have hunion : Finset.univ.filter (fun j2 : Fin n => j2.1 < j1.1) ∪
          Finset.univ.filter (fun j2 : Fin n => j1.1 < j2.1) = Finset.univ.erase j1 := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          and_true]
        constructor
        · rintro (h | h) <;> intro heq <;> subst heq <;> omega
        · intro hne
          have : j.1 ≠ j1.1 := fun h => hne (Fin.ext h)
          omega
      have hdj : Disjoint (Finset.univ.filter (fun j2 : Fin n => j2.1 < j1.1))
          (Finset.univ.filter (fun j2 : Fin n => j1.1 < j2.1)) := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        omega
      rw [← Finset.card_union_of_disjoint hdj, hunion, Finset.card_erase_of_mem (Finset.mem_univ j1),
        Finset.card_fin]
    have hlt_card : (Finset.univ.filter (fun j2 : Fin n => j2.1 < j1.1)).card = j1.1 := by
      have hrange : (Finset.univ.filter (fun j2 : Fin n => j2.1 < j1.1)).card = (Finset.range j1.1).card := by
        apply Finset.card_bij (fun j _ => j.1)
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact Finset.mem_range.mpr hj
        · intro a _ b _ hab; exact Fin.ext hab
        · intro m hm
          have hmlt : m < j1.1 := Finset.mem_range.mp hm
          exact ⟨⟨m, lt_trans hmlt j1.2⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hmlt, rfl⟩
      rw [hrange, Finset.card_range]
    omega
  rw [hc1, hc2, hc3]
  have hj1_lt : j1.1 < n := j1.2
  omega

private lemma main_proof :
    ∀ n : ℕ, OnlySimpleIntersections n → numRegions n = 6 * n ^ 2 + 1 := by
  intro n hsimple
  -- Handle n = 0 separately so `n - 1` arithmetic is completely clean
  rcases n with _ | m
  · unfold numRegions numEdges numVertices
    have hempty : interiorIntersections 0 = ∅ := by
      ext p; simp only [interiorIntersections, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨s1, _⟩; exact Fin.elim0 s1.1
    rw [hempty, Set.ncard_empty]
    simp
  set n := m + 1
  -- Unique intersection point function on crossing pairs
  have hex_pt : ∀ s1 s2 : SegId n, SegsCross s1 s2 →
      ∃! p : ℝ × ℝ, OnInternalSeg n (s1.1.1 + 1) s1.2.1 p ∧ OnInternalSeg n (s2.1.1 + 1) s2.2.1 p := by
    intro s1 s2 hc
    have hne := segsCross_ne hc
    rcases (segsCross_iff_exists_unique s1 s2 hne).1 hc with ⟨q, hq, huniq⟩
    refine ⟨affInv q, ?_, ?_⟩
    · dsimp only
      rw [onInternalSeg_iff_onAffSeg, onInternalSeg_iff_onAffSeg, affMap_affInv]
      exact hq
    · intro p' hp'
      rw [onInternalSeg_iff_onAffSeg, onInternalSeg_iff_onAffSeg] at hp'
      have hmap := huniq (affMap p') hp'
      rw [← affInv_affMap p', hmap]
  -- Choose the intersection point for each crossing pair
  classical
  let crossPt (s1 s2 : SegId n) (h : SegsCross s1 s2) : ℝ × ℝ :=
    (hex_pt s1 s2 h).exists.choose
  have hcrossPt_spec : ∀ s1 s2 (h : SegsCross s1 s2),
      OnInternalSeg n (s1.1.1 + 1) s1.2.1 (crossPt s1 s2 h) ∧
      OnInternalSeg n (s2.1.1 + 1) s2.2.1 (crossPt s1 s2 h) :=
    fun s1 s2 h => (hex_pt s1 s2 h).exists.choose_spec
  have hcrossPt_uniq : ∀ s1 s2 (h : SegsCross s1 s2) p,
      OnInternalSeg n (s1.1.1 + 1) s1.2.1 p →
      OnInternalSeg n (s2.1.1 + 1) s2.2.1 p →
      p = crossPt s1 s2 h := by
    intro s1 s2 h p hp1 hp2
    exact (hex_pt s1 s2 h).unique ⟨hp1, hp2⟩ (hcrossPt_spec s1 s2 h)
  -- For each s1, construct the Finset of interior intersection points on s1
  let segFinset (s1 : SegId n) : Finset (ℝ × ℝ) :=
    (Finset.univ.filter (fun s2 : SegId n => SegsCross s1 s2)).attach.image
      (fun x => crossPt s1 x.1 (Finset.mem_filter.mp x.2).2)
  have hsegFinset_eq : ∀ s1 : SegId n, (segFinset s1 : Set (ℝ × ℝ)) = segInteriorPts n s1 := by
    intro s1
    ext p
    simp only [Finset.mem_coe, segFinset, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists, Finset.mem_filter, Finset.mem_univ, segInteriorPts, interiorIntersections,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨s2, hc, rfl⟩
      have hspec := hcrossPt_spec s1 s2 hc
      exact ⟨⟨s1, s2, segsCross_ne hc, hspec.1, hspec.2⟩, hspec.1⟩
    · rintro ⟨⟨a, b, hab, ha, hb⟩, hp1⟩
      -- One of a, b is distinct from s1
      have hex2 : ∃ s2 : SegId n, s1 ≠ s2 ∧ OnInternalSeg n (s2.1.1 + 1) s2.2.1 p := by
        by_cases h1 : s1 = a
        · exact ⟨b, h1 ▸ hab, hb⟩
        · exact ⟨a, h1, ha⟩
      rcases hex2 with ⟨s2, hne, hp2⟩
      have hc : SegsCross s1 s2 := by
        apply (segsCross_iff_exists_unique s1 s2 hne).2
        exact ⟨affMap p, (onInternalSeg_iff_onAffSeg n s1 p).mp hp1,
          (onInternalSeg_iff_onAffSeg n s2 p).mp hp2⟩
      exact ⟨s2, hc, (hcrossPt_uniq s1 s2 hc p hp1 hp2).symm⟩
  have hseg_card : ∀ s1 : SegId n, (segFinset s1).card = 2 * (n - 1) := by
    intro s1
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_attach, card_crossSet]
    · intro ⟨a, ha⟩ ⟨b, hb⟩ hab
      dsimp only at hab
      apply Subtype.ext
      by_contra hne
      have hca := (Finset.mem_filter.mp ha).2
      have hcb := (Finset.mem_filter.mp hb).2
      have hpa := hcrossPt_spec s1 a hca
      have hpb := hcrossPt_spec s1 b hcb
      rw [← hab] at hpb
      exact hsimple (crossPt s1 a hca) s1 a b (segsCross_ne hca) (segsCross_ne hcb) hne
        hpa.1 hpa.2 hpb.2
  have hseg_ncard : ∀ s1 : SegId n, (segInteriorPts n s1).ncard = 2 * (n - 1) := by
    intro s1
    rw [← hsegFinset_eq s1, Set.ncard_coe_finset, hseg_card s1]
  -- Now construct the Finset of all interior intersections
  let allPts : Finset (ℝ × ℝ) := Finset.univ.biUnion segFinset
  have hallPts_eq : (allPts : Set (ℝ × ℝ)) = interiorIntersections n := by
    ext p
    simp only [Finset.mem_coe, allPts, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨s1, hp⟩
      have hmem : p ∈ (segFinset s1 : Set (ℝ × ℝ)) := hp
      rw [hsegFinset_eq s1] at hmem
      exact hmem.1
    · rintro ⟨s1, s2, hne, hp1, hp2⟩
      refine ⟨s1, ?_⟩
      change p ∈ (segFinset s1 : Set (ℝ × ℝ))
      rw [hsegFinset_eq s1]
      exact ⟨⟨s1, s2, hne, hp1, hp2⟩, hp1⟩
  -- Every point in allPts belongs to segFinset s for EXACTLY 2 segments s
  have hdeg2 : ∀ p ∈ allPts, (Finset.univ.filter (fun s : SegId n => p ∈ segFinset s)).card = 2 := by
    intro p hp
    have hp' : p ∈ interiorIntersections n := by
      rw [← hallPts_eq]; exact hp
    rcases hp' with ⟨s1, s2, hne, hp1, hp2⟩
    have hset : Finset.univ.filter (fun s : SegId n => p ∈ segFinset s) = {s1, s2} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hs
        have hs' : p ∈ segInteriorPts n s := by
          rw [← hsegFinset_eq s]; exact hs
        by_contra hnot
        push Not at hnot
        exact hsimple p s s1 s2 hnot.1 hnot.2 hne hs'.2 hp1 hp2
      · rintro (hs | hs)
        · rw [hs]
          change p ∈ (segFinset s1 : Set (ℝ × ℝ))
          rw [hsegFinset_eq s1]; exact ⟨⟨s1, s2, hne, hp1, hp2⟩, hp1⟩
        · rw [hs]
          change p ∈ (segFinset s2 : Set (ℝ × ℝ))
          rw [hsegFinset_eq s2]; exact ⟨⟨s1, s2, hne, hp1, hp2⟩, hp2⟩
    rw [hset, Finset.card_pair hne]
  -- Double counting: 2 * allPts.card = ∑ s : SegId n, (segFinset s).card
  have hdouble : 2 * allPts.card = ∑ s : SegId n, (segFinset s).card := by
    have h1 : 2 * allPts.card =
        ∑ p ∈ allPts, (Finset.univ.filter (fun s : SegId n => p ∈ segFinset s)).card := by
      rw [Finset.sum_congr rfl hdeg2, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [h1]
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    rw [← Finset.card_filter]
    have hsub : allPts.filter (fun p => p ∈ segFinset s) = segFinset s := by
      ext p
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      intro hp
      exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, hp⟩
    rw [hsub]
  have hseg_card_tot : ∑ s : SegId n, (segFinset s).card = 6 * n * (2 * (n - 1)) := by
    simp_rw [hseg_card]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      smul_eq_mul]
    ring
  have hallPts_card : allPts.card = 6 * n * (n - 1) := by
    have : 2 * allPts.card = 2 * (6 * n * (n - 1)) := by
      rw [hdouble, hseg_card_tot]; ring
    omega
  have hV : numVertices n = 6 * n ^ 2 + 6 := by
    unfold numVertices
    rw [← hallPts_eq, Set.ncard_coe_finset, hallPts_card]
    simp only [n, Nat.add_sub_cancel]
    ring
  have hE : numEdges n = 12 * n ^ 2 + 6 := by
    unfold numEdges
    simp_rw [hseg_ncard]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      smul_eq_mul]
    simp only [n, Nat.add_sub_cancel]
    ring
  unfold numRegions
  rw [hE, hV]
  have : 6 * n ^ 2 + 6 ≤ 12 * n ^ 2 + 6 := by nlinarith
  omega

end OMA.A357196Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a357196.main :=
  OMA.A357196Proof.main_proof
