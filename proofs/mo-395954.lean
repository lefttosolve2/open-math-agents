import OMAStatements.S_mo_395954
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

namespace OMA.Mo395954Proof

open OMA.S_mo_395954

private lemma amgm {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    27 * x * y * z ≤ (x + y + z) ^ 3 ∧
      (27 * x * y * z = (x + y + z) ^ 3 ↔ x = y ∧ y = z) := by
  have h :
      2 * ((x + y + z) ^ 3 - 27 * x * y * z) =
        (x - y) ^ 2 * (x + y + 7 * z) +
        (y - z) ^ 2 * (y + z + 7 * x) +
        (z - x) ^ 2 * (z + x + 7 * y) := by ring
  have hp : 0 < x + y + 7 * z := by positivity
  have hq : 0 < y + z + 7 * x := by positivity
  have h₁ := mul_nonneg (sq_nonneg (x - y)) hp.le
  have h₂ := mul_nonneg (sq_nonneg (y - z)) hq.le
  have h₃ : 0 ≤ (z - x) ^ 2 * (z + x + 7 * y) := by positivity
  refine ⟨by linarith only [h, h₁, h₂, h₃], ?_⟩
  constructor
  · intro he
    have e₁ : (x - y) ^ 2 * (x + y + 7 * z) = 0 := by
      linarith only [he, h, h₁, h₂, h₃]
    have e₂ : (y - z) ^ 2 * (y + z + 7 * x) = 0 := by
      linarith only [he, h, h₁, h₂, h₃]
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp e₁).resolve_right hp.ne')),
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp e₂).resolve_right hq.ne'))⟩
  · rintro ⟨rfl, rfl⟩
    ring

private lemma box_bound (a b c A : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hA : 0 < A) (hs : boxSurface a b c ≤ A) :
    (boxVolume a b c) ^ 2 ≤ (A / 6) ^ 3 ∧
      ((boxVolume a b c) ^ 2 = (A / 6) ^ 3 ↔
        a = Real.sqrt (A / 6) ∧ b = Real.sqrt (A / 6) ∧ c = Real.sqrt (A / 6)) := by
  obtain ⟨hamb, heq⟩ := amgm (mul_pos ha hb) (mul_pos hb hc) (mul_pos hc ha)
  unfold boxSurface at hs
  have ht : a * b + b * c + c * a ≤ A / 2 := by linarith only [hs]
  have ht₀ : 0 ≤ a * b + b * c + c * a := by positivity
  have hp := pow_le_pow_left₀ ht₀ ht 3
  have hv : 27 * boxVolume a b c ^ 2 = 27 * (a * b) * (b * c) * (c * a) := by
    unfold boxVolume
    ring
  have hA' : 27 * (A / 6) ^ 3 = (A / 2) ^ 3 := by ring
  refine ⟨by linarith only [hamb, hp, hv, hA'], ?_⟩
  constructor
  · intro he
    have he' : 27 * (a * b) * (b * c) * (c * a) = (a * b + b * c + c * a) ^ 3 := by
      linarith only [hamb, hp, hv, hA', he]
    obtain ⟨hab, hbc⟩ := heq.mp he'
    have hac : a = c := mul_left_cancel₀ hb.ne' (by simpa only [mul_comm b a] using hab)
    have hba : b = a := mul_left_cancel₀ hc.ne' (by simpa only [mul_comm c b] using hbc)
    have hpow : (a * b + b * c + c * a) ^ 3 = (A / 2) ^ 3 := by
      linarith only [hv, hA', he, he']
    have hsum := (pow_left_inj₀ ht₀ (by positivity : 0 ≤ A / 2)
      (by decide : (3 : ℕ) ≠ 0)).mp hpow
    rw [hba, ← hac] at hsum
    have hasq : a ^ 2 = A / 6 := by nlinarith only [hsum]
    have hae : a = Real.sqrt (A / 6) := by rw [← hasq, Real.sqrt_sq ha.le]
    exact ⟨hae, hba.trans hae, hac.symm.trans hae⟩
  · rintro ⟨hae, hbe, hce⟩
    rw [hae, hbe, hce]
    unfold boxVolume
    calc
      (Real.sqrt (A / 6) * Real.sqrt (A / 6) * Real.sqrt (A / 6)) ^ 2 =
          (Real.sqrt (A / 6) ^ 2) ^ 3 := by ring
      _ = (A / 6) ^ 3 := by rw [Real.sq_sqrt (by positivity)]

private lemma net_inside (x y : ℝ) (h : inCubeNet x y) : inTiltedSquare x y := by
  unfold inTiltedSquare
  rcases h with ⟨hx, hy⟩ | (⟨_, hx, hy⟩ | ⟨_, hy, hx⟩) | (⟨_, _, hy⟩ | ⟨_, _, hx⟩) <;>
    linarith

private lemma flap (x y : ℝ) (hx : 3 / 2 ≤ |x|) (hx' : |x| ≤ 2)
    (hy : |y| ≤ 2 - |x|) : inCubeNet x y ∧ inCubeNet y x :=
  ⟨Or.inr (Or.inr (Or.inl ⟨hx, hx', hy⟩)), Or.inr (Or.inr (Or.inr ⟨hx, hx', hy⟩))⟩

private lemma cover_top (u v : ℝ) (hu : |u| ≤ 1 / 2) (hv : |v| ≤ 1 / 2) :
    inCubeNet (2 - u) v ∨ inCubeNet (-2 - u) v ∨
      inCubeNet u (2 - v) ∨ inCubeNet u (-2 - v) := by
  rw [abs_le] at hu hv
  rcases le_total |v| |u| with h | h
  · rcases le_total 0 u with hsign | hsign
    · have hfold : |2 - u| = 2 - u := abs_of_nonneg (by linarith)
      rw [abs_of_nonneg hsign] at h
      exact Or.inl (flap (2 - u) v (by linarith) (by linarith) (by linarith)).1
    · have hfold : |-2 - u| = 2 + u := by rw [abs_of_nonpos (by linarith)]; ring
      rw [abs_of_nonpos hsign] at h
      exact Or.inr (Or.inl (flap (-2 - u) v (by linarith) (by linarith) (by linarith)).1)
  · rcases le_total 0 v with hsign | hsign
    · have hfold : |2 - v| = 2 - v := abs_of_nonneg (by linarith)
      rw [abs_of_nonneg hsign] at h
      exact Or.inr (Or.inr (Or.inl (flap (2 - v) u (by linarith) (by linarith) (by linarith)).2))
    · have hfold : |-2 - v| = 2 + v := by rw [abs_of_nonpos (by linarith)]; ring
      rw [abs_of_nonpos hsign] at h
      exact Or.inr (Or.inr (Or.inr (flap (-2 - v) u (by linarith) (by linarith) (by linarith)).2))

private lemma ceil_width {x w : ℝ} (hx : 0 < x) (hw : 0 < w) :
    1 ≤ ⌈x / w⌉₊ ∧ x ≤ (⌈x / w⌉₊ : ℝ) * w ∧
      (⌈x / w⌉₊ : ℝ) * w < x + w := by
  have hdiv := div_pos hx hw
  refine ⟨Nat.one_le_ceil_iff.mpr hdiv, (div_le_iff₀ hw).mp (Nat.le_ceil _), ?_⟩
  have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one hdiv.le) hw
  rwa [add_mul, div_mul_cancel₀ _ hw.ne', one_mul] at h

private lemma thin_strip (a b c ε : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hε : 0 < ε) :
    ∃ (w : ℝ) (N M : ℕ), 0 < w ∧ 1 ≤ N ∧ 1 ≤ M ∧
      c ≤ (N : ℝ) * w ∧ a ≤ (M : ℝ) * w ∧
      stripWrapArea a b w N M < boxSurface a b c + ε := by
  let k := 4 * (a + b) + 2
  have hk : 0 < k := by dsimp [k]; positivity
  let w := min 1 (ε / k)
  have hw : 0 < w := lt_min zero_lt_one (div_pos hε hk)
  have hw₁ : w ≤ 1 := min_le_left _ _
  have hwk : w * k ≤ ε := (le_div_iff₀ hk).mp (min_le_right _ _)
  obtain ⟨hN, hNlow, hNhigh⟩ := ceil_width hc hw
  obtain ⟨hM, hMlow, hMhigh⟩ := ceil_width ha hw
  refine ⟨w, ⌈c / w⌉₊, ⌈a / w⌉₊, hw, hN, hM, hNlow, hMlow, ?_⟩
  have hlat := mul_lt_mul_of_pos_left hNhigh (by positivity : 0 < 2 * (a + b))
  have hcap := mul_le_mul_of_nonneg_right hMhigh.le (by positivity : 0 ≤ b + w)
  have hw₂ := mul_le_mul_of_nonneg_left hw₁ hw.le
  unfold stripWrapArea boxSurface
  dsimp [k] at hwk
  nlinarith only [hlat, hcap, hw₂, hwk]

private lemma cube_strip (A ε : ℝ) (hA : 0 < A) (hε : 0 < ε) :
    ∃ (s w : ℝ) (N M : ℕ), 0 < s ∧ 0 < w ∧ 1 ≤ N ∧ 1 ≤ M ∧
      s ≤ (N : ℝ) * w ∧ s ≤ (M : ℝ) * w ∧
      stripWrapArea s s w N M ≤ A ∧
      (A / 6) * Real.sqrt (A / 6) - ε < boxVolume s s s := by
  let t := Real.sqrt (A / 6)
  have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have ht₂ : t ^ 2 = A / 6 := Real.sq_sqrt (by positivity)
  let d := min (t / 2) (ε / (6 * t ^ 2))
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have hd₁ : d ≤ t / 2 := min_le_left _ _
  have hd₂ : d * (6 * t ^ 2) ≤ ε :=
    (le_div_iff₀ (by positivity : 0 < 6 * t ^ 2)).mp (min_le_right _ _)
  let s := t - d
  have hs : 0 < s := by dsimp [s]; linarith
  have hst : s < t := sub_lt_self _ hd
  have hsurf : boxSurface s s s < A := by
    have hsq := pow_lt_pow_left₀ hst hs.le (by decide : (2 : ℕ) ≠ 0)
    unfold boxSurface
    nlinarith only [hsq, ht₂]
  obtain ⟨w, N, M, hw, hN, hM, hNs, hMs, harea⟩ :=
    thin_strip s s s (A - boxSurface s s s) hs hs hs (sub_pos.mpr hsurf)
  refine ⟨s, w, N, M, hs, hw, hN, hM, hNs, hMs, by linarith only [harea], ?_⟩
  have hst' := mul_le_mul_of_nonneg_left hst.le ht.le
  have hs₂ := pow_le_pow_left₀ hs.le hst.le 2
  have hdiff := mul_le_mul_of_nonneg_left
    (show t ^ 2 + t * s + s ^ 2 ≤ 3 * t ^ 2 by nlinarith only [hst', hs₂]) hd.le
  have hfactor : t ^ 3 - s ^ 3 = d * (t ^ 2 + t * s + s ^ 2) := by
    dsimp [s]
    ring
  change (A / 6) * t - ε < s * s * s
  rw [← ht₂]
  nlinarith only [hdiff, hfactor, hd₂, hε]

private lemma incenter_min (a b c da db dc : ℝ) (ht : IsTriangle a b c)
    (_ : 0 ≤ da) (_ : 0 ≤ db) (_ : 0 ≤ dc)
    (h : a * da + b * db + c * dc = 2 * heronArea a b c) :
    min da (min db dc) ≤ inradius a b c ∧
      (min da (min db dc) = inradius a b c ↔
        da = inradius a b c ∧ db = inradius a b c ∧ dc = inradius a b c) := by
  obtain ⟨ha, hb, hc, _, _, _⟩ := ht
  let s := semiperimeter a b c
  let r := inradius a b c
  let m := min da (min db dc)
  have hs : 0 < s := by dsimp [s, semiperimeter]; positivity
  have hrs : r * s = heronArea a b c := div_mul_cancel₀ _ hs.ne'
  have hrw : (a + b + c) * r = 2 * heronArea a b c := by
    calc
      _ = 2 * (r * s) := by dsimp [s, semiperimeter]; ring
      _ = _ := by rw [hrs]
  have h₁ := mul_nonneg ha.le (sub_nonneg.mpr (min_le_left da (min db dc)))
  have h₂ := mul_nonneg hb.le (sub_nonneg.mpr
    ((min_le_right da (min db dc)).trans (min_le_left db dc)))
  have h₃ := mul_nonneg hc.le (sub_nonneg.mpr
    ((min_le_right da (min db dc)).trans (min_le_right db dc)))
  have hdev : a * (da - m) + b * (db - m) + c * (dc - m) =
      (a + b + c) * (r - m) := by linear_combination h - hrw
  change 0 ≤ a * (da - m) at h₁
  change 0 ≤ b * (db - m) at h₂
  change 0 ≤ c * (dc - m) at h₃
  change m ≤ r ∧ (m = r ↔ da = r ∧ db = r ∧ dc = r)
  constructor
  · have hn : 0 ≤ (a + b + c) * (r - m) := by
      rw [← hdev]
      positivity
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hn (by positivity))
  · constructor
    · intro he
      have hz : a * (da - m) + b * (db - m) + c * (dc - m) = 0 :=
        hdev.trans (by rw [he, sub_self, mul_zero])
      have ea : a * (da - m) = 0 := by linarith only [h₁, h₂, h₃, hz]
      have eb : b * (db - m) = 0 := by linarith only [h₁, h₂, h₃, hz]
      have ec : c * (dc - m) = 0 := by linarith only [h₁, h₂, h₃, hz]
      exact ⟨(sub_eq_zero.mp ((mul_eq_zero.mp ea).resolve_left ha.ne')).trans he,
        (sub_eq_zero.mp ((mul_eq_zero.mp eb).resolve_left hb.ne')).trans he,
        (sub_eq_zero.mp ((mul_eq_zero.mp ec).resolve_left hc.ne')).trans he⟩
    · rintro ⟨ea, eb, ec⟩
      change min da (min db dc) = r
      simp only [ea, eb, ec, min_self]

private lemma heron_data {a b c : ℝ} (ht : IsTriangle a b c) :
    let s := semiperimeter a b c
    let D := heronArea a b c
    0 < s ∧ 0 < s - a ∧ 0 < s - b ∧ 0 < s - c ∧
      0 < D ∧ D ^ 2 = s * (s - a) * (s - b) * (s - c) := by
  obtain ⟨ha, hb, hc, hta, htb, htc⟩ := ht
  intro s D
  have hs : 0 < s := by dsimp [s, semiperimeter]; positivity
  have hx : 0 < s - a := by dsimp [s, semiperimeter]; linarith
  have hy : 0 < s - b := by dsimp [s, semiperimeter]; linarith
  have hz : 0 < s - c := by dsimp [s, semiperimeter]; linarith
  have hP : 0 < s * (s - a) * (s - b) * (s - c) := by positivity
  exact ⟨hs, hx, hy, hz, Real.sqrt_pos.mpr hP, Real.sq_sqrt hP.le⟩

private lemma scale_radius {D s : ℝ} (hs : 0 < s) (k : ℝ) :
    k * (D / s) ^ 2 * s ^ 2 = (k * D) * D := by
  rw [div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hs.ne')]
  ring

private lemma triangle_bound (a b c : ℝ) (ht : IsTriangle a b c) :
    3 * Real.sqrt 3 * (inradius a b c) ^ 2 ≤ heronArea a b c ∧
      (3 * Real.sqrt 3 * (inradius a b c) ^ 2 = heronArea a b c ↔ a = b ∧ b = c) := by
  let s := semiperimeter a b c
  let D := heronArea a b c
  let k := 3 * Real.sqrt 3
  obtain ⟨hs, hx, hy, hz, hD, hDsq⟩ := heron_data ht
  change 0 < s at hs
  change 0 < s - a at hx
  change 0 < s - b at hy
  change 0 < s - c at hz
  change 0 < D at hD
  change D ^ 2 = s * (s - a) * (s - b) * (s - c) at hDsq
  obtain ⟨ham, heq⟩ := amgm hx hy hz
  have hsq : (k * D) ^ 2 = s * (27 * (s - a) * (s - b) * (s - c)) := by
    dsimp [k]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hDsq]
    ring
  have hsum : s - a + (s - b) + (s - c) = s := by dsimp [s, semiperimeter]; ring
  have hsq' : (s ^ 2) ^ 2 = s * (s - a + (s - b) + (s - c)) ^ 3 := by rw [hsum]; ring
  have hkn : 0 ≤ k * D := by dsimp [k]; positivity
  have hle : k * D ≤ s ^ 2 := (sq_le_sq₀ hkn (sq_nonneg s)).mp (by
    rw [hsq, hsq']
    exact mul_le_mul_of_nonneg_left ham hs.le)
  have he : k * D = s ^ 2 ↔ a = b ∧ b = c := by
    rw [← sq_eq_sq₀ hkn (sq_nonneg s), hsq, hsq', mul_right_inj' hs.ne', heq]
    constructor <;> rintro ⟨e₁, e₂⟩ <;>
      exact ⟨by linarith only [e₁], by linarith only [e₂]⟩
  change k * (D / s) ^ 2 ≤ D ∧ (k * (D / s) ^ 2 = D ↔ a = b ∧ b = c)
  constructor
  · apply (mul_le_mul_iff_left₀ (pow_pos hs 2)).mp
    rw [scale_radius hs, mul_comm D (s ^ 2)]
    exact mul_le_mul_of_nonneg_right hle hD.le
  · rw [← mul_left_inj' (pow_ne_zero 2 hs.ne'), scale_radius hs,
      mul_comm D (s ^ 2), mul_left_inj' hD.ne']
    exact he

private lemma skinny (M : ℝ) (hM : 0 < M) :
    ∃ a b c : ℝ, IsTriangle a b c ∧ M * (inradius a b c) ^ 2 < heronArea a b c := by
  let a := M + 1
  have htri : IsTriangle a a 2 := by
    dsimp [IsTriangle, a]
    exact ⟨by linarith, by linarith, by norm_num, by linarith, by linarith, by linarith⟩
  let s := semiperimeter a a 2
  let D := heronArea a a 2
  obtain ⟨hs, _, _, _, hD, hDsq⟩ := heron_data htri
  change 0 < s at hs
  change 0 < D at hD
  change D ^ 2 = s * (s - a) * (s - a) * (s - 2) at hDsq
  have hsa : s - a = 1 := by dsimp [s, semiperimeter]; ring
  have hMs : M < s := by dsimp [s, semiperimeter, a]; linarith
  have hDs : D < s := (sq_lt_sq₀ hD.le hs.le).mp (by
    rw [hDsq, hsa]
    nlinarith only [hs])
  have hlt : M * D < s ^ 2 := calc
    M * D < M * s := mul_lt_mul_of_pos_left hDs hM
    _ < s ^ 2 := by simpa only [pow_two] using mul_lt_mul_of_pos_right hMs hs
  refine ⟨a, a, 2, htri, ?_⟩
  change M * (D / s) ^ 2 < D
  apply (mul_lt_mul_iff_left₀ (pow_pos hs 2)).mp
  rw [scale_radius hs, mul_comm D (s ^ 2)]
  exact mul_lt_mul_of_pos_right hlt hD

end OMA.Mo395954Proof

open OMA.Mo395954Proof in
theorem OMA.solution : type_of% @OMA.S_mo_395954.main := by
  refine ⟨box_bound, ⟨?_, net_inside, cover_top⟩, ⟨thin_strip, cube_strip⟩,
    incenter_min, ⟨triangle_bound, skinny⟩⟩
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num
