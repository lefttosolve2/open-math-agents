import OMAStatements.S_mo_308792

open OMA.S_mo_308792

theorem OMA.solution : type_of% @OMA.S_mo_308792.main := by
  intro z0 hy ε he
  obtain ⟨n, hn⟩ := exists_int_gt (max (1 : ℝ) (max (1 / z0.im) (8 / ε)))
  have hn1 : (1 : ℝ) < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hny : 1 / z0.im < (n : ℝ) :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hn
  have hne : 8 / ε < (n : ℝ) :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hnz : 0 < n := by exact_mod_cast hn0
  have hny' : 1 < (n : ℝ) * z0.im := (div_lt_iff₀ hy).mp hny
  have hne' : 8 < (n : ℝ) * ε := (div_lt_iff₀ he).mp hne
  let k : ℤ := ⌊z0.re * (n : ℝ)⌋
  let l : ℤ := ⌊z0.im * (n : ℝ)⌋
  have hk₁ : (k : ℝ) ≤ z0.re * n := Int.floor_le _
  have hk₂ : z0.re * n < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hl₁ : (l : ℝ) ≤ z0.im * n := Int.floor_le _
  have hl₂ : z0.im * n < (l : ℝ) + 1 := Int.lt_floor_add_one _
  have hl0 : (0 : ℝ) < l := by linarith
  have hlz : 0 < l := by exact_mod_cast hl0
  let a : ℤ := 1 + 2*n*l + 2*(k+l)*n^2*l
  let d : ℤ := 1 - 2*n*l - 2*(k-l)*n^2*l
  let b : ℤ := -4*k*l - 2*(k^2-l^2)*n*l
  let c : ℤ := 2*n^3*l
  let t : ℝ := 1 / (n : ℝ)
  let S : ℝ := t^2
  let X : ℝ := (k : ℝ) / n + S
  let Y : ℝ := (l : ℝ) / n
  let r : ℝ := Real.sqrt (Y^2 + S^2)
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : t < 1 := by
    dsimp [t]
    apply (div_lt_iff₀ hn0).2
    simpa using hn1
  have hte : t < ε/8 := by
    dsimp [t]
    apply (div_lt_iff₀ hn0).2
    nlinarith
  have hS : 0 < S := by dsimp [S]; positivity
  have hSt : S < t := by
    dsimp [S]
    nlinarith [mul_pos ht (sub_pos.mpr ht1)]
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hrr : r^2 = Y^2 + S^2 := Real.sq_sqrt (by positivity)
  have hYr : Y ≤ r := by
    apply le_of_sq_le_sq _ hr
    nlinarith [sq_nonneg S]
  have hrY : r ≤ Y + S := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [mul_pos hY hS]
  have hrpos : 0 < r := hY.trans_le hYr
  have hklo : (k : ℝ) / n ≤ z0.re := (div_le_iff₀ hn0).2 hk₁
  have hkhi : z0.re < (k : ℝ) / n + t := by
    dsimp [t]
    rw [← add_div]
    exact (lt_div_iff₀ hn0).2 hk₂
  have hylo : Y ≤ z0.im := (div_le_iff₀ hn0).2 hl₁
  have hyhi : z0.im < Y + t := by
    dsimp [Y, t]
    rw [← add_div]
    exact (lt_div_iff₀ hn0).2 hl₂
  have hXerr : |X - z0.re| ≤ t := by
    apply abs_le.mpr
    dsimp [X]
    constructor <;> linarith
  have hRerr : |r - z0.im| ≤ t := by
    apply abs_le.mpr
    constructor <;> linarith
  have hdet : a*d-b*c = 1 := by
    dsimp [a,b,c,d]
    ring
  have htrace : a+d = 2 + 4*n^2*l^2 := by dsimp [a,d]; ring
  have htr : 2 < |a+d| := by
    have hp : 0 < 4*n^2*l^2 := by positivity
    rw [htrace, abs_of_pos (by linarith)]
    linarith
  have HC : (d : ℝ) - (a : ℝ) = -2 * (c : ℝ) * X := by
    dsimp [a,d,c,X,S,t]
    push_cast
    field_simp [ne_of_gt hn0]
    <;> ring
  have HB : (b : ℝ) = (c : ℝ) * (r^2 - X^2) := by
    rw [hrr]
    dsimp [b,c,X,Y,S,t]
    push_cast
    field_simp [ne_of_gt hn0]
    <;> ring
  refine ⟨a,b,c,d,hdet,htr,X+r,X-r,by linarith,?_,?_,⟨X,r⟩,hrpos,?_,?_⟩
  · rw [HC, HB]
    ring
  · rw [HC, HB]
    ring
  · rw [dist_eq_norm]
    have H := Complex.norm_le_abs_re_add_abs_im ((⟨X,r⟩ : ℂ) - z0)
    simp only [Complex.sub_re, Complex.sub_im] at H
    change ‖(⟨X,r⟩ : ℂ) - z0‖ ≤ |X-z0.re| + |r-z0.im| at H
    linarith
  · change (X - ((X+r)+(X-r))/2)^2 + r^2 = (((X+r)-(X-r))/2)^2
    ring
