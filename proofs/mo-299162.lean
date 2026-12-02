import OMAStatements.S_mo_299162
import Mathlib
open OMA.S_mo_299162 Filter
open scoped BigOperators
private lemma tri (i j k : ℤ) : d i k ≤ d i j + d j k := by
  unfold d
  grind [abs_le, le_abs_self, neg_le_abs]
private lemma est {n N : ℕ} {a k : ℤ} {V u : ℤ → ℝ} {c r t : ℝ} (hc : 0<c) (hn : 0<n) (hk : k ∈ box a N) (hs : ∀ j ∉ box a N, u j=0) (hf : ∀ j ∈ box a N, A V u j = if j=k then t else 0) (hr : r+c+Real.log 4 ≤ c*(n:ℝ)/20) (h : ∀ i ∈ box a N, ∃ b, box b n ⊆ box a N ∧ (∀ j ∈ box a N, d i j < n/10 → j ∈ box b n) ∧ localBound b n V c r) (j : ℤ) (hj : j ∈ box a N) : |u j| ≤ (2*|t|)*Real.exp (-c/2*d j k+r) := by
  let w := fun x => |u x| * Real.exp (c/2*d x k)
  obtain ⟨i,hi,hm⟩ := (box a N).exists_max_image w ⟨k,hk⟩
  obtain ⟨b,hb,near,loc⟩ := h i hi
  have hii := near i hi (by simp [d]; positivity)
  obtain ⟨g,hg,rep⟩ := loc i hii
  let W := Real.exp (c/2*d i k)
  have edge (x y : ℤ) (hx : x ∈ box b n) (hy : y ∉ box b n) (hxy : d x y ≤ 1) : |g x * u y| * W ≤ w i / 4 := by
    by_cases hy' : y ∈ box a N
    · have hd : (n:ℝ)/10 ≤ d i y := le_of_not_gt (fun hh => hy (near y hy' hh))
      have he : -c*d i x+r + c/2*d i k ≤ c/2*d y k - Real.log 4 := by nlinarith [mul_nonneg hc.le (sub_nonneg.mpr (tri i x y)), mul_nonneg hc.le (sub_nonneg.mpr (tri i y k)), mul_nonneg hc.le (sub_nonneg.mpr hd), mul_nonneg hc.le (sub_nonneg.mpr hxy)]
      calc
        _ ≤ |u y| * (Real.exp (-c*d i x+r) * W) := by rw [abs_mul]; nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr (hg x hx)) (abs_nonneg (u y))) (Real.exp_pos (c/2*d i k)).le]
        _ ≤ |u y| * Real.exp (c/2*d y k - Real.log 4) := by apply mul_le_mul_of_nonneg_left _ (abs_nonneg _); exact (Real.exp_add ..).symm.le.trans (Real.exp_le_exp.mpr he)
        _ = w y / 4 := by rw [Real.exp_sub, Real.exp_log (by norm_num : (0:ℝ)<4)]; dsimp [w]; ring
        _ ≤ _ := by gcongr; exact hm y hy'
    · rw [hs y hy',mul_zero,abs_zero,zero_mul]; dsimp [w]; positivity
  have L := edge b (b-1) (by simp [box]; omega) (by simp [box]) (by simp [d])
  have U := edge (b+n-1) (b+n) (by simp [box]; omega) (by simp [box]) (by simp [d] <;> ring_nf <;> norm_num)
  have sumEq : (∑ x ∈ box b n, g x * A V u x) = if k ∈ box b n then g k*t else 0 := by
    calc
      _ = ∑ x ∈ box b n, (if x=k then g k*t else 0) := by apply Finset.sum_congr rfl; intro x hx; rw [hf x (hb hx)]; split_ifs <;> simp_all
      _ = _ := by simp
  have src : |(if k ∈ box b n then g k*t else 0)| * W ≤ |t| * Real.exp r := by
    split_ifs with hK
    · rw [abs_mul]; calc
        _ ≤ |t| * (Real.exp (-c*d i k+r)*W) := by dsimp [W]; nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr (hg k hK)) (abs_nonneg t)) (Real.exp_pos (c/2*d i k)).le]
        _ ≤ _ := by apply mul_le_mul_of_nonneg_left _ (abs_nonneg _); dsimp [W]; rw [← Real.exp_add, Real.exp_le_exp]; have hD : 0 ≤ d i k := abs_nonneg _; nlinarith [mul_nonneg hc.le hD]
    · simp; positivity
  have rep' := rep u
  rw [sumEq] at rep'
  have ab : |u i| ≤ |(if k ∈ box b n then g k*t else 0)| + |g b * u (b-1)| + |g (b+n-1)*u (b+n)| := by
    calc
      _ = _ := congrArg (abs (α := ℝ)) rep'
      _ ≤ _ := by grw [abs_sub,abs_sub]
  have hmax : w i ≤ 2 * |t| * Real.exp r := by
    have hh := mul_le_mul_of_nonneg_right ab (Real.exp_pos (c/2*d i k)).le
    dsimp only [w,W] at L U src ⊢
    linarith
  have hh := (hm j hj).trans hmax
  dsimp [w] at hh
  rw [show -c/2*d j k+r = r-(c/2*d j k) by ring, Real.exp_sub,← mul_div_assoc]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr hh
private noncomputable def ext {s : Finset ℤ} (u : s → ℝ) (i : ℤ) := if hi : i ∈ s then u ⟨i,hi⟩ else 0
private noncomputable def mat (s : Finset ℤ) (V : ℤ → ℝ) : (s → ℝ) →ₗ[ℝ] (s → ℝ) where
  toFun u i := A V (ext u) i
  map_add' u v := by ext i; simp [A,ext,Pi.add_apply]; split_ifs <;> ring
  map_smul' t u := by ext i; simp [A,ext,Pi.smul_apply,smul_eq_mul]; split_ifs <;> ring
 theorem OMA.solution : type_of% @OMA.S_mo_299162.main := by
  classical
  intro v θ ω E c hc r hr
  refine ⟨fun n => r n + Real.log 4, ?_, ?_⟩
  · simp_rw [add_div]; simpa using hr.add (tendsto_const_div_atTop_nhds_zero_nat (Real.log 4))
  have ht := hr.add (tendsto_const_div_atTop_nhds_zero_nat (c+Real.log 4))
  filter_upwards [ht.eventually_lt_const (show (0:ℝ)+0<c/20 by linarith), eventually_gt_atTop 0] with n hsmall hn
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  change r n / n + (c+Real.log 4)/n < _ at hsmall
  rw [← add_div] at hsmall
  have hsize : r n+c+Real.log 4 ≤ c*n/20 := by linarith [(div_lt_iff₀ hn').mp hsmall]
  intro a N hN h k hk
  let s := box a N
  let V := fun z : ℤ => v (θ+z • ω)-E
  have inj : Function.Injective (mat s V) := by
    rw [injective_iff_map_eq_zero]; intro u hu; funext i
    have hh := est (u := ext u) (V := V) (t := 0) hc hn hk (by intro j hj; simp [ext,s,hj]) (by intro j hj; simp only [ite_self]; exact congrFun hu (⟨j,hj⟩ : s)) hsize h i i.property
    simpa [ext,i.property] using abs_nonpos_iff.mp (by simpa using hh : |ext u i| ≤ 0)
  obtain ⟨u,hu⟩ := LinearMap.surjective_of_injective inj (fun i => if i.val=k then 1 else 0)
  have hs : ∀ j ∉ box a N, ext u j=0 := by intro j hj; simp [ext,s,hj]
  have hf : ∀ j ∈ box a N, A V (ext u) j = if j=k then 1 else 0 := fun j hj => congrFun hu ⟨j,hj⟩
  refine ⟨ext u, ⟨hs,hf,?_⟩, ?_⟩
  · intro j hj
    have hh := est hc hn hk hs hf hsize h j hj
    rw [← add_assoc, Real.exp_add, Real.exp_log (by norm_num : (0:ℝ)<4)]
    simp only [abs_one,mul_one,neg_div] at hh
    linarith [Real.exp_pos (-(c/2)*d j k+r n)]
  · rintro y ⟨ys,yf,-⟩
    let z : s → ℝ := fun i => y i
    have he : ext z = y := by
      funext j
      by_cases hj : j ∈ s
      · simp [ext,z,hj]
      · simp [ext,hj,ys j hj]
    have hz : mat s V z = mat s V u := by rw [hu]; funext i; change A V (ext z) i = _; rw [he]; exact yf i i.property
    rw [← inj hz,he]
