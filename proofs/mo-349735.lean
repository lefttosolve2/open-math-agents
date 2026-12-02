import OMAStatements.S_mo_349735
import Mathlib

open OMA.S_mo_349735

/-- A set of integers inside a real interval of length `L` has at most `⌊L⌋ + 1` elements. -/
theorem OMA.intcount349735 (S : Finset ℤ) (lo L : ℝ) (hL : 0 ≤ L)
    (h : ∀ a ∈ S, lo ≤ (a : ℝ) ∧ (a : ℝ) ≤ lo + L) : S.card ≤ ⌊L⌋₊ + 1 := by
  have hsub : S ⊆ Finset.Icc ⌈lo⌉ ⌊lo + L⌋ := fun a ha =>
    Finset.mem_Icc.2 ⟨Int.ceil_le.2 (h a ha).1, Int.le_floor.2 (h a ha).2⟩
  have hcard := Finset.card_le_card hsub
  rw [Int.card_Icc] at hcard
  have h1 : ⌊lo + L⌋ ≤ ⌈lo⌉ + ⌊L⌋ := by
    have h0 : lo + L ≤ ((⌈lo⌉ : ℤ) : ℝ) + L := by linarith [Int.le_ceil lo]
    calc ⌊lo + L⌋ ≤ ⌊((⌈lo⌉ : ℤ) : ℝ) + L⌋ := Int.floor_le_floor h0
      _ = ⌈lo⌉ + ⌊L⌋ := Int.floor_intCast_add _ _
  have h2 : ((⌊L⌋₊ : ℕ) : ℤ) = ⌊L⌋ := Int.natCast_floor_eq_floor hL
  omega

theorem OMA.strip349735 (B : ℕ) (u v M L : ℝ) (hM : 0 ≤ M) (hu : u ≠ 0)
    (hL : 2 * M / |u| ≤ L) (S : Finset (ℤ × ℤ))
    (hS : ∀ p ∈ S, p.2 ∈ Finset.Icc (-(B : ℤ)) B ∧ |(p.1 : ℝ) * u - (p.2 : ℝ) * v| ≤ M) :
    S.card ≤ (2 * B + 1) * (⌊L⌋₊ + 1) := by
  classical
  have hupos : 0 < |u| := abs_pos.2 hu
  have hL0 : 0 ≤ 2 * M / |u| := by positivity
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p : ℤ × ℤ => p.2)
    (t := Finset.Icc (-(B : ℤ)) B) (fun p hp => (hS p hp).1)]
  have hI : (Finset.Icc (-(B : ℤ)) B).card = 2 * B + 1 := by
    rw [Int.card_Icc]
    omega
  rw [← hI]
  refine (Finset.sum_le_card_nsmul _ _ _ ?_).trans (le_of_eq (smul_eq_mul _ _))
  intro b _
  have hinj : Set.InjOn (fun p : ℤ × ℤ => p.1) ↑(S.filter (fun p => p.2 = b)) := by
    intro p hp q hq h
    have hp' := (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).2
    have hq' := (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).2
    exact Prod.ext h (hp'.trans hq'.symm)
  rw [← Finset.card_image_of_injOn hinj]
  refine (OMA.intcount349735 _ ((b : ℝ) * v / u - M / |u|) (2 * M / |u|) hL0 ?_).trans
    (Nat.add_le_add_right (Nat.floor_le_floor hL) 1)
  intro a ha
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨hpS, hpb⟩ := Finset.mem_filter.1 hp
  have h1 := (hS p hpS).2
  rw [hpb] at h1
  have h2 : |(p.1 : ℝ) - (b : ℝ) * v / u| ≤ M / |u| := by
    rw [le_div_iff₀ hupos, ← abs_mul]
    have e : ((p.1 : ℝ) - (b : ℝ) * v / u) * u = (p.1 : ℝ) * u - (b : ℝ) * v := by
      field_simp
    rw [e]
    exact h1
  have h3 := abs_le.1 h2
  have h4 : 2 * M / |u| = M / |u| + M / |u| := by ring
  constructor
  · linarith [h3.1]
  · linarith [h3.2]

theorem OMA.solution : type_of% @OMA.S_mo_349735.main := by
  intro T1 T2 M k hT1 hT2 hM hk
  classical
  unfold count
  refine (Finset.sum_le_card_nsmul _ _ _ ?_).trans (le_of_eq (smul_eq_mul _ _))
  intro z hz
  have hzn : T2 < ‖(z : ℂ)‖ := by
    simp only [annulus, Finset.mem_filter] at hz
    exact hz.2.1
  obtain ⟨W, hWdef⟩ : ∃ W : ℂ, W = (z : ℂ) ^ k := ⟨_, rfl⟩
  rw [← hWdef]
  have hTk : 0 < T2 ^ k := by positivity
  have hW : T2 ^ k < ‖W‖ := by
    rw [hWdef, norm_pow]
    exact pow_lt_pow_left₀ hzn hT2.le (by omega)
  have hW2 : ‖W‖ ^ 2 = W.re ^ 2 + W.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hsum : (T2 ^ k) ^ 2 < W.re ^ 2 + W.im ^ 2 := by
    rw [← hW2]
    exact pow_lt_pow_left₀ hW hTk.le two_ne_zero
  have hbox : ∀ x ∈ annulus T1, x.re ∈ Finset.Icc (-((⌊2 * T1⌋₊ : ℕ) : ℤ)) ⌊2 * T1⌋₊
      ∧ x.im ∈ Finset.Icc (-((⌊2 * T1⌋₊ : ℕ) : ℤ)) ⌊2 * T1⌋₊ := by
    intro x hx
    simp only [annulus, Finset.mem_filter, Finset.mem_image, Finset.mem_product] at hx
    obtain ⟨⟨p, ⟨hp1, hp2⟩, rfl⟩, -⟩ := hx
    exact ⟨hp1, hp2⟩
  have hre : ∀ x : GaussianInt, ((x : ℂ) * W).re = (x.re : ℝ) * W.re - (x.im : ℝ) * W.im := by
    intro x
    rw [Complex.mul_re, ← GaussianInt.intCast_re, ← GaussianInt.intCast_im]
  have hLgen : ∀ t : ℝ, (T2 ^ k) ^ 2 < 2 * t ^ 2 → t ≠ 0 ∧
      2 * M / |t| ≤ 2 * Real.sqrt 2 * M / T2 ^ k := by
    intro t ht
    have ht0 : t ≠ 0 := by
      rintro rfl
      nlinarith [sq_nonneg (T2 ^ k)]
    refine ⟨ht0, ?_⟩
    rw [div_le_div_iff₀ (abs_pos.2 ht0) hTk]
    have h1 : T2 ^ k ≤ Real.sqrt 2 * |t| := by
      have h2 : (T2 ^ k) ^ 2 ≤ (Real.sqrt 2 * |t|) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), sq_abs]
        linarith
      exact (pow_le_pow_iff_left₀ hTk.le (by positivity) two_ne_zero).1 h2
    nlinarith [mul_le_mul_of_nonneg_left h1 hM]
  rcases le_total (W.im ^ 2) (W.re ^ 2) with hc | hc
  · obtain ⟨hu0, hL⟩ := hLgen W.re (by linarith)
    have hmain := OMA.strip349735 ⌊2 * T1⌋₊ W.re W.im M _ hM hu0 hL
      (((annulus T1).filter (fun x : GaussianInt => |((x : ℂ) * W).re| ≤ M)).image
        (fun x => (x.re, x.im))) (by
        intro p hp
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
        have hx' := Finset.mem_filter.1 hx
        refine ⟨(hbox x hx'.1).2, ?_⟩
        rw [← hre]
        exact hx'.2)
    rw [Finset.card_image_of_injective _
      (fun x y h => Zsqrtd.ext (congrArg Prod.fst h) (congrArg Prod.snd h))] at hmain
    exact hmain
  · obtain ⟨hv0, hL⟩ := hLgen W.im (by linarith)
    have hL' : 2 * M / |(-W.im)| ≤ 2 * Real.sqrt 2 * M / T2 ^ k := by
      rw [abs_neg]
      exact hL
    have hmain := OMA.strip349735 ⌊2 * T1⌋₊ (-W.im) (-W.re) M _ hM (neg_ne_zero.2 hv0) hL'
      (((annulus T1).filter (fun x : GaussianInt => |((x : ℂ) * W).re| ≤ M)).image
        (fun x => (x.im, x.re))) (by
        intro p hp
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
        have hx' := Finset.mem_filter.1 hx
        refine ⟨(hbox x hx'.1).1, ?_⟩
        have e : (x.im : ℝ) * (-W.im) - (x.re : ℝ) * (-W.re)
            = (x.re : ℝ) * W.re - (x.im : ℝ) * W.im := by ring
        rw [e, ← hre]
        exact hx'.2)
    rw [Finset.card_image_of_injective _
      (fun x y h => Zsqrtd.ext (congrArg Prod.snd h) (congrArg Prod.fst h))] at hmain
    exact hmain
