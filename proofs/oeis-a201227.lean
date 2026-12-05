import OMAStatements.S_oeis_a201227

open OMA.S_oeis_a201227 Filter Topology

theorem OMA.solution : type_of% @OMA.S_oeis_a201227.main := by
  let s := Real.sqrt 5
  let l := 9+4*s
  let u := 9-4*s
  let A := 128250+57375*s
  let B := 128250-57375*s
  have hs : s^2 = 5 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hl : 1 < l := by dsimp [l]; linarith
  have hl0 : 0 < l := zero_lt_one.trans hl
  have hA : 0 < A := by dsimp [A]; linarith
  have hlu : l*u = 1 := by dsimp [l,u]; linear_combination -16*hs
  have hls : l^2-18*l+1=0 := by dsimp [l]; linear_combination 16*hs
  have hus : u^2-18*u+1=0 := by dsimp [u]; linear_combination 16*hs
  have hrec (x : ℝ) (hx : x^2-18*x+1=0) (n : ℕ) :
      x^(n+3) = 19*x^(n+2)-19*x^(n+1)+x^n := by
    simp only [pow_add]
    linear_combination x^n*(x-1)*hx
  have closed (n : ℕ) : (a (n+1) : ℝ) = A*l^n+B*u^n-37125 := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rcases n with _ | _ | _ | n
      · norm_num [a,A,B]
      · norm_num [a,A,B,l,u]
        linear_combination -459000*hs
      · norm_num [a,A,B,l,u]
        linear_combination -12366000*hs
      · have e : (a (n+3+1) : ℝ) = 19*(a (n+2+1) : ℝ)-19*(a (n+1+1) : ℝ)+(a (n+1) : ℝ) := by
          change ((19*a (n+3)-19*a (n+2)+a (n+1) : ℤ) : ℝ) = _
          push_cast
          rfl
        rw [e,ih (n+2) (by omega),ih (n+1) (by omega),ih n (by omega), hrec l hls, hrec u hus]
        ring
  have hu : 0 < u := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hl0.le h]
  have h₁ : |u/l| < 1 := by
    rw [abs_of_nonneg (div_nonneg hu.le hl0.le),div_lt_iff₀ hl0,one_mul]
    dsimp [u,l]
    have hs' : 0 < s := Real.sqrt_pos.2 (by norm_num)
    linarith
  have h₂ : |1/l| < 1 := by rw [abs_of_pos (div_pos zero_lt_one hl0),div_lt_iff₀ hl0,one_mul]; exact hl
  let g (n : ℕ) := A+B*(u/l)^n-37125*(1/l)^n
  have hg : Tendsto g atTop (𝓝 A) := by
    have h := ((tendsto_const_nhds : Tendsto (fun _ : ℕ => A) atTop (𝓝 A)).add ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one h₁).const_mul B)).sub
      ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one h₂).const_mul (37125:ℝ))
    simpa [g] using h
  have e (n : ℕ) : (a (n+1) : ℝ) = l^n*g n := by
    rw [closed]
    dsimp [g]
    rw [div_pow,div_pow,one_pow]
    field_simp [pow_ne_zero _ hl0.ne'] <;> ring
  apply (tendsto_add_atTop_iff_nat 1).mp
  have hgs : Tendsto (fun n => g (n+1)) atTop (𝓝 A) := (tendsto_add_atTop_iff_nat 1).mpr hg
  have H := (hgs.div hg hA.ne').const_mul l
  have he (n : ℕ) : (a (n+1+1) : ℝ)/(a (n+1) : ℝ) = l*(g (n+1)/g n) := by
    rw [e (n+1),e n,pow_succ,mul_assoc,mul_div_mul_left _ _ (pow_ne_zero _ hl0.ne'),mul_div_assoc]
  exact (by simpa only [div_self hA.ne',mul_one] using H.congr' (.of_forall fun n => (he n).symm) :
    Tendsto (fun n : ℕ => (a (n+1+1) : ℝ)/(a (n+1) : ℝ)) atTop (𝓝 l))
