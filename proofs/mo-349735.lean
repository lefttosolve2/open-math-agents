import OMAStatements.S_mo_349735

/-! Slicing proof for Stanley Yao Xiao, MathOverflow 349735. -/
namespace MO349735
open OMA.S_mo_349735


private theorem residue_rigid (N : ℕ) (x y : ℤ) (he : (x : ZMod N) = (y : ZMod N))
    (hd : (y-x).natAbs < N) : x = y := by
  by_contra hne
  have hz : y-x ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hdiv := (ZMod.intCast_eq_intCast_iff_dvd_sub x y N).mp he
  have h := Int.natAbs_le_of_dvd_ne_zero hdiv hz
  exact (not_le_of_gt hd) (by simpa only [Int.natAbs_natCast] using h)

private theorem strip_oriented (s : Finset GaussianInt) (B D : ℕ) (f g : GaussianInt → ℤ)
    (hcoords : ∀ x y, f x = f y → g x = g y → x = y)
    (hbound : ∀ x ∈ s, (f x).natAbs ≤ B)
    (hfiber : ∀ x ∈ s, ∀ y ∈ s, f x = f y → (g x - g y).natAbs ≤ D) :
    s.card ≤ (2*B+1)*(D+1) := by
  classical
  let encode : ↥s → ZMod (2*B+1) × ZMod (D+1) := fun x => (f x.val, g x.val)
  have inj : Function.Injective encode := by
    intro x y h
    have he : (f x.val : ZMod (2*B+1)) = (f y.val : ZMod (2*B+1)) := congrArg Prod.fst h
    have he' : (g x.val : ZMod (D+1)) = (g y.val : ZMod (D+1)) := congrArg Prod.snd h
    have hdiff : (f y.val - f x.val).natAbs ≤ (f y.val).natAbs + (f x.val).natAbs := by
      simpa only [sub_eq_add_neg, Int.natAbs_neg] using Int.natAbs_add_le (f y.val) (-(f x.val))
    have hx := hbound x.val x.property
    have hy := hbound y.val y.property
    have eqf := residue_rigid _ _ _ he (by omega)
    have hg := hfiber y.val y.property x.val x.property eqf.symm
    exact Subtype.ext (hcoords _ _ eqf (residue_rigid _ _ _ he' (by omega)))
  simpa only [Fintype.card_coe, Fintype.card_prod, ZMod.card] using Fintype.card_le_of_injective encode inj

theorem strip (s : Finset GaussianInt) (B D : ℕ)
    (hb : ∀ x ∈ s, x.re.natAbs ≤ B ∧ x.im.natAbs ≤ B)
    (hs : (∀ x ∈ s, ∀ y ∈ s, x.re = y.re → (x.im - y.im).natAbs ≤ D) ∨
          (∀ x ∈ s, ∀ y ∈ s, x.im = y.im → (x.re - y.re).natAbs ≤ D)) :
    s.card ≤ (2*B+1)*(D+1) := by
  rcases hs with hr | hi
  · exact strip_oriented s B D (fun x => x.re) (fun x => x.im)
      (fun _ _ h₁ h₂ => Zsqrtd.ext_iff.mpr ⟨h₁, h₂⟩) (fun x hx => (hb x hx).1) hr
  · exact strip_oriented s B D (fun x => x.im) (fun x => x.re)
      (fun _ _ h₁ h₂ => Zsqrtd.ext_iff.mpr ⟨h₂, h₁⟩) (fun x hx => (hb x hx).2) hi



theorem largeCoord (w : ℂ) : ‖w‖ ≤ Real.sqrt 2 * |w.re| ∨ ‖w‖ ≤ Real.sqrt 2 * |w.im| := by
  have h (x : ℝ) (hx : w.re ^ 2 + w.im ^ 2 ≤ 2 * x ^ 2) :
      ‖w‖ ≤ Real.sqrt 2 * |x| := by
    apply (sq_le_sq₀ (norm_nonneg w) (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg x))).mp
    rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_abs]
    simpa only [pow_two] using hx
  rcases le_total (w.im ^ 2) (w.re ^ 2) with hi | hr
  · exact Or.inl (h w.re (by linarith))
  · exact Or.inr (h w.im (by linarith))

private theorem boxed {T : ℝ} {x : GaussianInt} (h : x ∈ annulus T) :
    x.re.natAbs ≤ ⌊2*T⌋₊ ∧ x.im.natAbs ≤ ⌊2*T⌋₊ := by
  classical
  unfold annulus at h
  rcases Finset.mem_image.mp (Finset.mem_filter.mp h).1 with ⟨⟨a,b⟩,hab,rfl⟩
  rcases Finset.mem_product.mp hab with ⟨ha,hb⟩
  have ⟨ha₁,ha₂⟩ := Finset.mem_Icc.mp ha
  have ⟨hb₁,hb₂⟩ := Finset.mem_Icc.mp hb
  change a.natAbs ≤ _ ∧ b.natAbs ≤ _
  omega

private theorem narrow {a b : ℤ} {c P M : ℝ} (hP : 0 < P) (hM : 0 ≤ M)
    (hc : P ≤ Real.sqrt 2 * |c|) (h : |((a:ℝ)-b)*c| ≤ 2*M) :
    (a-b).natAbs ≤ ⌊2 * Real.sqrt 2 * M / P⌋₊ := by
  apply (Nat.le_floor_iff (show 0 ≤ 2 * Real.sqrt 2 * M / P by positivity)).mpr
  rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, le_div_iff₀ hP]
  rw [abs_mul] at h
  calc
    |(a:ℝ)-b| * P ≤ |(a:ℝ)-b| * (Real.sqrt 2 * |c|) := mul_le_mul_of_nonneg_left hc (abs_nonneg _)
    _ = (|(a:ℝ)-b| * |c|) * Real.sqrt 2 := by ring
    _ ≤ (2*M) * Real.sqrt 2 := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)
    _ = _ := by ring

private theorem slice {T₁ T₂ M : ℝ} {k : ℕ} (h₂ : 0 < T₂) (hM : 0 ≤ M)
    (z : GaussianInt) (hz : z ∈ annulus T₂) :
    ((annulus T₁).filter (fun x : GaussianInt => |((x : ℂ) * (z : ℂ)^k).re| ≤ M)).card ≤
      (2 * ⌊2*T₁⌋₊ + 1) * (⌊2 * Real.sqrt 2 * M / T₂^k⌋₊ + 1) := by
  classical
  let w : ℂ := (z : ℂ)^k
  let s := (annulus T₁).filter (fun x : GaussianInt => |((x : ℂ) * w).re| ≤ M)
  apply strip s _ _ (fun x hx => boxed (Finset.mem_filter.mp hx).1)
  have hr : T₂ < ‖(z : ℂ)‖ := (Finset.mem_filter.mp hz).2.1
  have hp : T₂^k ≤ ‖w‖ := by
    dsimp [w]; rw [norm_pow]; exact pow_le_pow_left₀ h₂.le hr.le _
  have value (x : GaussianInt) (hx : x ∈ s) : |(x.re:ℝ)*w.re - (x.im:ℝ)*w.im| ≤ M := by
    simpa only [Complex.mul_re, GaussianInt.toComplex_def₂] using (Finset.mem_filter.mp hx).2
  have diff (x : GaussianInt) (hx : x ∈ s) (y : GaussianInt) (hy : y ∈ s) :
      |((x.re:ℝ)*w.re - (x.im:ℝ)*w.im)-((y.re:ℝ)*w.re - (y.im:ℝ)*w.im)| ≤ 2*M := by
    exact (abs_sub _ _).trans (by linarith [value x hx, value y hy])
  rcases largeCoord w with hr | hi
  · right
    intro x hx y hy he
    apply narrow (c := w.re) (pow_pos h₂ _) hM (hp.trans hr)
    have hd := diff x hx y hy
    rw [he] at hd
    convert hd using 2 <;> ring
  · left
    intro x hx y hy he
    apply narrow (c := w.im) (pow_pos h₂ _) hM (hp.trans hi)
    have hd := diff y hy x hx
    rw [he] at hd
    convert hd using 2 <;> ring

end MO349735

open MO349735 OMA.S_mo_349735

theorem OMA.solution : type_of% @OMA.S_mo_349735.main := by
  classical
  intro T₁ T₂ M k h₁ h₂ hM hk
  unfold count
  calc
    _ ≤ ∑ _z ∈ annulus T₂, ((2 * ⌊2*T₁⌋₊ + 1) * (⌊2 * Real.sqrt 2 * M / T₂^k⌋₊ + 1)) :=
      Finset.sum_le_sum (fun z hz => slice h₂ hM z hz)
    _ = (annulus T₂).card * ((2 * ⌊2*T₁⌋₊ + 1) * (⌊2 * Real.sqrt 2 * M / T₂^k⌋₊ + 1)) := by simp
