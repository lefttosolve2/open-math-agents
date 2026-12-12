import OMAReductions.R_oeis_a262922_R2

-- Step oeis-a262922.R2.H1
-- Credit: @ipt01titus (periodic gcd words and signed second differences)

/-!
The proof through A262922Shifts.no_growing_period is due to @yxchen-leo.
The subsequent A262922PeriodicWord section derives a growing affine period from
an eventually periodic gcd word and closes the distinct R2.H1 goal.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/224529
namespace A262922Odd

open OMA.S_oeis_a262922

def update (R x m : ℕ) : ℕ :=
  if x.gcd m = 1 then x + m + R else x / x.gcd m

theorem div_update {R x m : ℕ} (h : x.gcd m ≠ 1) :
    update R x m * x.gcd m = x := by
  simpa [update, h] using Nat.div_mul_cancel (Nat.gcd_dvd_left x m)

theorem positive_value (R initial : ℕ) (hi : 0 < initial) (n : ℕ) :
    0 < sequence R initial n := by
  induction n with
  | zero => exact hi
  | succ n ih =>
    change 0 < update R (sequence R initial n) (n + 2)
    unfold update
    split
    · omega
    · exact Nat.div_pos (Nat.le_of_dvd ih (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ ih)

theorem line_of_second_difference (f : ℕ → ℕ)
    (h : ∀ k, f (k+2) + f k = 2*f (k+1)) (k : ℕ) :
    f k = f 0 + k * (f 1 - f 0) := by
  have step (j : ℕ) : f (j+1) + f 0 = f j + f 1 := by
    induction j with
    | zero => simp [Nat.add_comm]
    | succ j ih =>
      change f (j+2) + f 0 = f (j+1) + f 1
      have := h j
      omega
  have balance (j : ℕ) : f j + j*f 0 = f 0 + j*f 1 := by
    induction j with
    | zero => simp
    | succ j ih => have := step j; simp only [Nat.succ_mul]; omega
  have ordered : f 0 ≤ f 1 := by
    by_contra! hn
    have hmul := Nat.mul_le_mul_left (f 0 + 1) (show f 1 + 1 ≤ f 0 by omega)
    have := balance (f 0 + 1)
    simp only [Nat.mul_add, Nat.mul_one] at hmul
    omega
  have eqv : f 1 = f 0 + (f 1 - f 0) := by omega
  have := balance k
  conv at this => rhs; rw [eqv, Nat.mul_add]
  omega

/-- Affine progressions of input and output values for one step. -/
structure Step (R T m a p b q : ℕ) : Prop where
  law : ∀ k, b + k*q = update R (a+k*p) (m+k*T)

private theorem gcd_constant {R T m a p b q : ℕ} (h : Step R T m a p b q)
    (hm : 0 < m) (hb : 0 < b) (hq : 0 < q) (t : ℕ)
    (ht : (a+t*p).gcd (m+t*T) ≠ 1) :
    ∃ d, d ∣ T ∧ (∀ k, (a+k*p).gcd (m+k*T) = d) ∧ ∀ k, a+k*p = (b+k*q)*d := by
  let d := (a+t*p).gcd (m+t*T)
  have hd : 0 < d := Nat.gcd_pos_of_pos_right _ (by omega)
  have htm : (b+t*q)*d = a+t*p := by rw [h.law t]; exact div_update ht
  let v := t + d * (p*b+q*a+1)
  have hc₁ : d ∣ a+v*p := by
    have hdiv := Nat.dvd_add (Nat.gcd_dvd_left (a+t*p) (m+t*T)) (dvd_mul_right d ((p*b+q*a+1)*p))
    dsimp [v]; convert hdiv using 1; ring
  have hc₂ : d ∣ m+v*T := by
    have hdiv := Nat.dvd_add (Nat.gcd_dvd_right (a+t*p) (m+t*T)) (dvd_mul_right d ((p*b+q*a+1)*T))
    dsimp [v]; convert hdiv using 1; ring
  have hgv : (a+v*p).gcd (m+v*T) ≠ 1 := by
    intro one
    have hdv := Nat.dvd_gcd hc₁ hc₂
    rw [one] at hdv
    exact ht (Nat.eq_one_of_dvd_one hdv)
  let y := b+v*q
  have hdvy : y ∣ a+v*p := by
    use (a+v*p).gcd (m+v*T)
    change a+v*p = (b+v*q)*_
    rw [h.law v]; exact (div_update hgv).symm
  have big : p*b+q*a < y := by
    have h1 := Nat.le_mul_of_pos_left (p*b+q*a+1) hd
    have h2 := Nat.le_mul_of_pos_right v hq
    dsimp [y, v] at *
    omega
  have he : q*(a+v*p) + p*b = p*y + q*a := by dsimp [y]; ring
  have hmod := congrArg (fun w => w % y) he
  have hz₁ : (q*(a+v*p)) % y = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvy q)
  change (q*(a+v*p)+p*b) % y = (p*y+q*a) % y at hmod
  rw [Nat.add_mod, hz₁, Nat.zero_add, Nat.mod_mod, Nat.mul_comm p y, Nat.mul_add_mod] at hmod
  rw [Nat.mod_eq_of_lt (by omega : p*b < y), Nat.mod_eq_of_lt (by omega : q*a < y)] at hmod
  have hp : p = q*d := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < b+t*q by omega)
    calc
      p*(b+t*q) = q*(a+t*p) := by nlinarith [hmod]
      _ = (q*d)*(b+t*q) := by rw [← htm]; ring
  have ha : a = b*d := by rw [hp] at htm; nlinarith [htm]
  have value (k : ℕ) : a+k*p = (b+k*q)*d := by rw [ha,hp]; ring
  have divisor (k : ℕ) : (a+k*p).gcd (m+k*T) = d := by
    have hne : (a+k*p).gcd (m+k*T) ≠ 1 := by
      intro hone
      have heq := h.law k
      rw [update, if_pos hone] at heq
      have hle := Nat.le_mul_of_pos_right (b+k*q) hd
      have hv := value k
      omega
    apply Nat.eq_of_mul_eq_mul_left (show 0 < b+k*q by omega)
    rw [← value k, h.law k]
    exact div_update hne
  have d0 := Nat.gcd_dvd_right (a+0*p) (m+0*T)
  have d1 := Nat.gcd_dvd_right (a+1*p) (m+1*T)
  rw [divisor] at d0 d1
  simp only [zero_mul,one_mul,add_zero] at d0 d1
  exact ⟨d,(Nat.dvd_add_iff_right d0).mpr d1,divisor,value⟩

theorem branches {R T m a p b q : ℕ} (h : Step R T m a p b q)
    (hm : 0 < m) (hb : 0 < b) (hq : 0 < q) :
    (∀ k, (a+k*p).gcd (m+k*T) = 1) ∨
    ∃ d, 1 < d ∧ d ∣ T ∧ (∀ k, (a+k*p).gcd (m+k*T) = d) ∧ ∀ k, a+k*p = (b+k*q)*d := by
  by_cases hall : ∀ k, (a+k*p).gcd (m+k*T) = 1
  · exact Or.inl hall
  · push Not at hall
    obtain ⟨t, ht⟩ := hall
    obtain ⟨d,hd,hg,hval⟩ := gcd_constant h hm hb hq t ht
    have hpos := Nat.gcd_pos_of_pos_right (a+t*p) (show 0 < m+t*T by omega)
    have he := hg t
    exact Or.inr ⟨d,by omega,hd,hg,hval⟩

end A262922Odd

namespace A262922Integral

open A262922Odd OMA.S_oeis_a262922

/-- Does one of the next steps divide by a proper divisor greater than six? -/
def detects (R x m : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    let g := x.gcd m
    (6 < g && g < m) || detects R (update R x m) (m+1) fuel

private def checkRow (R : ℕ) : Bool :=
  (List.range (2*R+8)).all fun i => detects R (i+1) 2 87

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem all_rows : (List.range 46).all (fun r => checkRow (r+4)) = true := by
  decide

/-- A finite certificate for all 2806 extrapolated starting values in the small-parameter case. -/
theorem finite_obstruction {R x : ℕ} (hR : 4 ≤ R) (hR' : R ≤ 49)
    (hx : 0 < x) (hx' : x ≤ 2*R+8) : detects R x 2 87 = true := by
  have rows := List.all_eq_true.mp all_rows (R-4) (List.mem_range.mpr (by omega))
  rw [show R-4+4=R by omega] at rows
  have hits := List.all_eq_true.mp rows (x-1) (List.mem_range.mpr (by omega))
  rwa [show x-1+1=x by omega] at hits

/-- A step of an affine progression extrapolated to modulus `m`. In the last
case the physical gcd grows linearly and the following phase is constant. -/
inductive Rule (R m : ℕ) (x : ℤ) (u : ℕ) (y : ℤ) (v : ℕ) : Prop where
  | add : x.natAbs.gcd m = 1 → v = u+1 → y = x + m + R → Rule R m x u y v
  | div (g : ℕ) : 1 < g → x.natAbs.gcd m = g → u = g*v → x = (g:ℤ)*y → Rule R m x u y v
  | reset : 0 < u → x = (m:ℤ)*u → v = 0 → y = (u:ℤ) → Rule R m x u y v

structure Orbit (R T : ℕ) where
  x : ℕ → ℤ
  u : ℕ → ℕ
  cycle : ∀ i, u (i+T) = u i
  shift : ∀ i, x (i+T) = x i + (T:ℤ)*u i
  flatpos : ∀ i, u i = 0 → 0 < x i
  law : ∀ i, Rule R i (x i) (u i) (x (i+1)) (u (i+1))

private theorem iter {f : ℕ → ℕ} {T : ℕ} (h : ∀ i, f (i+T)=f i) (i k : ℕ) :
    f (i+k*T) = f i := by
  induction k with
  | zero => simp
  | succ k ih => rwa [Nat.succ_mul, ← Nat.add_assoc, h]

private theorem maximum (f : ℕ → ℕ) {T : ℕ} (ht : 0 < T) (h : ∀ i, f (i+T)=f i) :
    ∃ j, ∀ i, f i ≤ f j := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image (Finset.range T) f ⟨0,Finset.mem_range.mpr ht⟩
  use j
  intro i
  have hi : i%T + (i/T)*T = i := by rw [Nat.mul_comm (i/T),Nat.mod_add_div]
  rw [← hi,iter h]
  exact hj _ (Finset.mem_range.mpr (Nat.mod_lt _ ht))

/-- A drop in every four steps bounds the maximum of a periodic nonnegative function. -/
theorem cap {f : ℕ → ℕ} {T C D : ℕ} (ht : 0 < T) (hc : ∀ i, f (i+T)=f i)
    (step : ∀ i, f (i+1) ≤ f i+C)
    (cut : ∀ i, ∃ j, i ≤ j ∧ j ≤ i+3 ∧ 2*f (j+1) ≤ f j+D) (i : ℕ) :
    f i ≤ D+6*C := by
  obtain ⟨j,hj⟩ := maximum f ht hc
  let b := j+4*T-4
  have hb : b+4=j+4*T := by dsimp [b]; omega
  obtain ⟨k,hl,hu,hk⟩ := cut b
  have grow (n a : ℕ) : f (n+a) ≤ f n + a*C := by
    induction a with
    | zero => simp
    | succ a ih =>
      have hh := step (n+a)
      rw [Nat.add_succ,Nat.succ_mul]
      change f ((n+a)+1) ≤ f n+(a*C+C)
      omega
  let d := b+3-k
  have hd : d ≤ 3 := by dsimp [d]; omega
  have he : k+1+d=b+4 := by dsimp [d]; omega
  have top := grow (k+1) d
  rw [he,hb,iter hc] at top
  have le := Nat.mul_le_mul_right C hd
  have := hj k
  have := hj i
  omega

private theorem signed_odd {x : ℤ} {m : ℕ} (hm : m%2=0) (hg : x.natAbs.gcd m=1) :
    x%2=1 := by
  by_contra! h
  have he : 2 ∣ x.natAbs := Int.natCast_dvd.mp (by omega : (2:ℤ) ∣ x)
  have hh := Nat.dvd_gcd he (show 2 ∣ m by omega)
  rw [hg] at hh
  omega

private theorem Orbit.rising {R T : ℕ} (o : Orbit R T) (i : ℕ) (hr : o.u (i+1)=o.u i+1) :
    (o.x i).natAbs.gcd i=1 ∧ o.x (i+1)=o.x i+i+R := by
  cases o.law i with
  | add hg _ hx => exact ⟨hg,hx⟩
  | div g hg _ hu _ =>
    have := Nat.le_mul_of_pos_left (o.u (i+1)) (show 0 < g by omega)
    omega
  | reset _ _ hu _ => omega

private theorem Orbit.breaks {R T : ℕ} (o : Orbit R T) (i : ℕ) :
    ∃ j, i ≤ j ∧ j ≤ i+3 ∧ o.u (j+1) ≠ o.u j+1 := by
  by_contra! h
  let m := i+i%2
  have hm : m%2=0 := by dsimp [m]; omega
  have hmi : i ≤ m ∧ m+2 ≤ i+3 := by dsimp [m]; omega
  obtain ⟨hg₀,hx₀⟩ := o.rising m (h _ (by omega) (by omega))
  obtain ⟨_,hx₁⟩ := o.rising (m+1) (h _ (by omega) (by omega))
  obtain ⟨hg₂,_⟩ := o.rising (m+2) (h _ (by omega) (by omega))
  have odd₀ := signed_odd hm hg₀
  have odd₂ := signed_odd (show (m+2)%2=0 by omega) hg₂
  change o.x (m+2) = o.x (m+1) + ((m+1:ℕ):ℤ) + R at hx₁
  push_cast at hx₁
  omega

private theorem Orbit.slope_bound {R T : ℕ} (o : Orbit R T) (ht : 0 < T) (i : ℕ) : o.u i ≤ 6 := by
  have alt (j : ℕ) : o.u (j+1)=o.u j+1 ∨ 2*o.u (j+1) ≤ o.u j := by
    cases o.law j with
    | add _ hu _ => exact Or.inl hu
    | div g hg _ hu _ => exact Or.inr (hu ▸ Nat.mul_le_mul_right _ (by omega))
    | reset _ _ hu _ => exact Or.inr (by omega)
  apply cap (C:=1) (D:=0) ht o.cycle
  · intro j; rcases alt j with h|h <;> omega
  · intro j
    obtain ⟨k,hl,hu,hk⟩ := o.breaks j
    exact ⟨k,hl,hu,by simpa using (alt k).resolve_left hk⟩

private def Orbit.w {R T : ℕ} (o : Orbit R T) (i : ℕ) : ℤ :=
  ((i:ℤ)-1+R)*o.u i - o.x i

private theorem Orbit.error_bound {R T : ℕ} (o : Orbit R T) (ht : 0 < T) (i : ℕ) : o.w i ≤ 42 := by
  let f (j : ℕ) := (o.w j).toNat
  have per (j : ℕ) : f (j+T)=f j := by
    unfold f Orbit.w
    rw [o.cycle,o.shift,Nat.cast_add]
    congr 1
    ring
  have alt (j : ℕ) : (o.u (j+1)=o.u j+1 ∧ f (j+1) ≤ f j+6) ∨
      2*f (j+1) ≤ f j+6 := by
    have bs := o.slope_bound ht j
    cases o.law j with
    | add _ hu hx =>
      have hw : o.w (j+1)=o.w j+o.u j := by unfold Orbit.w; rw [hu,hx]; push_cast; ring
      exact Or.inl ⟨hu, by dsimp [f]; omega⟩
    | div g hg _ hu hx =>
      have hw : (g:ℤ)*o.w (j+1)=o.w j+o.u j := by unfold Orbit.w; rw [hu,hx]; push_cast; ring
      right
      dsimp [f]
      by_cases hp : 0 < o.w (j+1)
      · have hh := mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ g by omega) (le_of_lt hp)
        omega
      · omega
    | reset _ _ hu hx =>
      have hw : o.w (j+1)=-(o.u j:ℤ) := by simp [Orbit.w,hu,hx]
      right; dsimp [f]; omega
  have hf : f i ≤ 42 := by
    apply cap (C:=6) (D:=6) ht per
    · intro j; rcases alt j with h|h <;> omega
    · intro j
      obtain ⟨k,hl,hu,hk⟩ := o.breaks j
      exact ⟨k,hl,hu,(alt k).resolve_left (fun h => hk h.1)⟩
  dsimp [f] at hf
  omega

private theorem Orbit.flat_peak {R T : ℕ} (o : Orbit R T) (ht : 0 < T) {i : ℕ} (hi : o.u i=0) :
    ∃ j, 0 < o.u j ∧ o.x j=(j:ℤ)*o.u j ∧ o.x i ≤ o.u j := by
  let f (k : ℕ) := if o.u k=0 then (o.x k).toNat else 0
  have cyc (k : ℕ) : f (k+T)=f k := by
    dsimp [f]; rw [o.shift,o.cycle]; by_cases h : o.u k=0 <;> simp [h]
  obtain ⟨k,hk⟩ := maximum f ht cyc
  let j := k+T-1
  have hj : j+1=k+T := by dsimp [j]; omega
  have top (n : ℕ) : f n ≤ f (j+1) := by rw [hj,cyc]; exact hk n
  have ip := o.flatpos i hi
  have fi : 0 < f i := by simp [f,hi,ip]
  have hp : 0 < f (j+1) := lt_of_lt_of_le fi (top i)
  have hz : o.u (j+1)=0 := by by_contra h; simp [f,h] at hp
  have jp := o.flatpos (j+1) hz
  have dom := top i
  simp [f,hi,hz] at dom
  cases o.law j with
  | add _ hu _ => omega
  | div g hg _ hu hx =>
    have hzero : o.u j=0 := by simp [hu,hz]
    have pred := top j
    simp [f,hzero,hz] at pred
    have hh := mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ g by omega) (le_of_lt jp)
    omega
  | reset hs hx _ hy => exact ⟨j,hs,hx,by omega⟩

private theorem Orbit.gcd_bound {R T : ℕ} (o : Orbit R T) (ht : 0 < T) (i : ℕ) :
    (o.x i).natAbs.gcd i ≤ 6 ∨ (o.x i).natAbs.gcd i=i := by
  cases o.law i with
  | add hg _ _ => exact Or.inl (by omega)
  | div g hg he hu hx =>
    left
    by_cases hv : o.u (i+1)=0
    · have hz : o.u i=0 := by simp [hu,hv]
      obtain ⟨j,_,_,hsmall⟩ := o.flat_peak ht hz
      have hj := o.slope_bound ht j
      have hy := o.flatpos (i+1) hv
      have hh := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ o.x (i+1) by omega) (show (0:ℤ) ≤ g by omega)
      rw [mul_one] at hh
      omega
    · have hs := o.slope_bound ht i
      have hh := Nat.le_mul_of_pos_right g (show 0 < o.u (i+1) by omega)
      omega
  | reset _ hx _ _ =>
    right
    simp [hx, Int.natAbs_mul]

private theorem Orbit.small_seed {R T : ℕ} (o : Orbit R T) (ht : 0 < T) (hr : 4 ≤ R) :
    0 < o.x 2 ∧ o.x 2 ≤ 2*(R:ℤ)+8 := by
  have one : -1 ≤ o.x 1 ∧ o.x 1 ≤ (R:ℤ)+6 := by
    cases o.law 0 with
    | add hg _ hx =>
      simp only [Nat.gcd_zero_right] at hg
      change o.x 1=o.x 0+((0:ℕ):ℤ)+R at hx
      rcases Int.natAbs_eq (o.x 0) with he|he <;> rw [hg] at he <;> omega
    | div g hg he _ hx =>
      simp only [Nat.gcd_zero_right] at he
      rcases Int.natAbs_eq (o.x 0) with hp|hp <;> rw [he] at hp
      · have hy : o.x 1=1 := by nlinarith [mul_eq_zero.mp (show (g:ℤ)*(o.x 1-1)=0 by linarith)]
        omega
      · have hy : o.x 1= -1 := by
          have hh : (g:ℤ)*(o.x 1+1)=0 := by nlinarith
          rcases mul_eq_zero.mp hh with hh|hh <;> omega
        omega
    | reset _ _ _ hy => change o.x 1=(o.u 0:ℤ) at hy; have := o.slope_bound ht 0; omega
  cases o.law 1 with
  | add _ _ hx => change o.x 2=o.x 1+((1:ℕ):ℤ)+R at hx; omega
  | div g hg he _ _ => simp at he; omega
  | reset hs _ _ hy => change o.x 2=(o.u 1:ℤ) at hy; have := o.slope_bound ht 1; omega

private theorem Orbit.regular {R T : ℕ} (o : Orbit R T) {i : ℕ} (hi : 2 ≤ i) (hp : 0 < o.x i) :
    0 < o.x (i+1) ∧ (o.x (i+1)).toNat = update R (o.x i).toNat i := by
  have hcast : ((o.x i).toNat:ℤ)=o.x i := by omega
  have abs : (o.x i).natAbs=(o.x i).toNat := by have := Int.natAbs_of_nonneg (le_of_lt hp); omega
  cases o.law i with
  | add hg _ hx =>
    rw [abs] at hg
    rw [update,if_pos hg]
    omega
  | div g hg he _ hx =>
    rw [abs] at he
    have hy : 0 < o.x (i+1) := by by_contra! h; have := mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ) ≤ g by omega) h; omega
    have hn : (o.x i).toNat = (o.x (i+1)).toNat*g := by
      zify; rw [Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega),hx,mul_comm]
    rw [update,if_neg (by omega),he,hn,Nat.mul_div_cancel _ (by omega)]
    exact ⟨hy,rfl⟩
  | reset hs hx _ hy =>
    have hn : (o.x i).toNat=o.u i*i := by rw [hx,Int.toNat_mul (by positivity) (by positivity)]; simp [Nat.mul_comm]
    have hg : (o.x i).toNat.gcd i=i := by rw [hn,Nat.gcd_mul_left_left]
    rw [update,if_neg (by omega),hg,hn,Nat.mul_div_cancel _ (by omega),hy]
    simpa using hs

/-- No extrapolated orbit with integral slopes satisfies the recurrence when R ≥ 4. -/
theorem no_orbit {R T : ℕ} (hr : 4 ≤ R) (ht : 0 < T) (o : Orbit R T) : False := by
  by_cases large : 50 ≤ R
  · have noreset (j : ℕ) (hs : 0 < o.u j) (hx : o.x j=(j:ℤ)*o.u j) : False := by
      have hh := o.error_bound ht j
      have hw : o.w j=((R:ℤ)-1)*o.u j := by unfold Orbit.w; rw [hx]; ring
      have hl := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ o.u j by omega) (show (0:ℤ) ≤ R-1 by omega)
      rw [mul_one] at hl
      omega
    have hs : 0 < o.u 0 := by
      by_contra! h
      obtain ⟨j,hj,hx,_⟩ := o.flat_peak ht (show o.u 0=0 by omega)
      exact noreset _ hj hx
    have hg := o.gcd_bound ht 0
    simp only [Nat.gcd_zero_right] at hg
    have hx : o.x 0 ≤ 6 := by rcases Int.natAbs_eq (o.x 0) with h|h <;> omega
    have hh := o.error_bound ht 0
    have hw : o.w 0=((R:ℤ)-1)*o.u 0-o.x 0 := by unfold Orbit.w; ring
    have hl := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ o.u 0 by omega) (show (0:ℤ) ≤ (R:ℤ)-1 by omega)
    rw [mul_one] at hl
    omega
  · obtain ⟨hp,hb⟩ := o.small_seed ht hr
    have hn := finite_obstruction hr (by omega) (x:=(o.x 2).toNat) (by omega) (by omega)
    have miss (fuel i : ℕ) (hi : 2 ≤ i) (hx : 0 < o.x i) : detects R (o.x i).toNat i fuel=false := by
      induction fuel generalizing i with
      | zero => rfl
      | succ fuel ih =>
        obtain ⟨hnext,hy⟩ := o.regular hi hx
        have hcast : ((o.x i).toNat:ℤ)=o.x i := by omega
        have abs : (o.x i).natAbs=(o.x i).toNat := by have := Int.natAbs_of_nonneg (le_of_lt hx); omega
        have hg := o.gcd_bound ht i
        rw [abs] at hg
        simp [detects,←hy,ih (i+1) (by omega) hnext]
        omega
    rw [miss 87 2 (by omega) hp] at hn
    contradiction

private def extrap (a K T u : ℕ) : ℤ := (a:ℤ)-(K*T*u:ℕ)

private theorem specialize_gcd {a K T u i d : ℕ} (hd : 0 < d) (hdT : d ∣ T)
    (hg : ∀ k, (a+k*(T*u)).gcd (K*T+i+k*T) = d) :
    (extrap a K T u).natAbs.gcd i = d := by
  let x := extrap a K T u
  have h0 : a.gcd (K*T+i)=d := by simpa using hg 0
  have hbase : d ∣ K*T := dvd_mul_of_dvd_right hdT K
  have da : d ∣ a := h0 ▸ Nat.gcd_dvd_left _ _
  have dm : d ∣ K*T+i := h0 ▸ Nat.gcd_dvd_right _ _
  have dx : d ∣ x.natAbs := by
    apply Int.natCast_dvd.mp
    exact dvd_sub (Int.natCast_dvd_natCast.mpr da) (Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_left hbase u))
  have lower : d ∣ x.natAbs.gcd i := Nat.dvd_gcd dx ((Nat.dvd_add_iff_right hbase).mpr dm)
  have pulls (z : ℕ) (hz : 0 < z) (zx : z ∣ x.natAbs) (zi : z ∣ i) : z ∣ d := by
    let k := K*(z-1)
    have hk : K+k=K*z := by
      change K+K*(z-1)=K*z
      have e : z-1+1=z := by omega
      conv => rhs; rw [← e,Nat.mul_add,Nat.mul_one]
      omega
    have hkT : z ∣ K*T+k*T := by rw [←Nat.add_mul,hk]; exact dvd_mul_of_dvd_left (dvd_mul_left z K) T
    have hx : (a+k*(T*u):ℕ) = x+((K*T+k*T)*u:ℕ) := by dsimp [x,extrap]; ring
    have za : z ∣ a+k*(T*u) := by
      apply Int.natCast_dvd_natCast.mp
      rw [hx]
      exact dvd_add (Int.natCast_dvd.mpr zx) (Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_left hkT u))
    have zm : z ∣ K*T+i+k*T := by
      rw [show K*T+i+k*T=K*T+k*T+i by omega]; exact dvd_add hkT zi
    rw [← hg k]
    exact Nat.dvd_gcd za zm
  let z := x.natAbs.gcd i
  have zx : z ∣ x.natAbs := Nat.gcd_dvd_left _ _
  have zi : z ∣ i := Nat.gcd_dvd_right _ _
  have hz : 0 < z := by
    by_contra! hn
    have hzero : z=0 := by omega
    rw [hzero,Nat.zero_dvd] at zx zi
    have hh := pulls (d+1) (by omega) (zx ▸ dvd_zero _) (zi ▸ dvd_zero _)
    have := Nat.le_of_dvd hd hh
    omega
  exact Nat.dvd_antisymm (pulls z hz zx zi) lower

private theorem flat_to_flat {R T m a b : ℕ} (h : Step R T m a 0 b 0) (ht : 0 < T)
    (hm : 0 < m) (hb : 0 < b) :
    ∃ g, 1 < g ∧ g ∣ T ∧ (∀ k, a.gcd (m+k*T)=g) ∧ a=b*g := by
  have law (k : ℕ) : b=update R a (m+k*T) := by simpa using h.law k
  have le : b ≤ a := by
    have hh := law (b+1)
    have big := Nat.le_mul_of_pos_right (b+1) ht
    by_cases h1 : a.gcd (m+(b+1)*T)=1
    · rw [update,if_pos h1] at hh; omega
    · rw [update,if_neg h1] at hh
      exact hh ▸ Nat.div_le_self _ _
  have never (k : ℕ) : a.gcd (m+k*T) ≠ 1 := by
    intro he
    have hh := law k
    rw [update,if_pos he] at hh
    omega
  have prod (k : ℕ) : b*(a.gcd (m+k*T))=a := by
    rw [law k]; exact div_update (never k)
  let g := a.gcd (m+0*T)
  have same (k : ℕ) : a.gcd (m+k*T)=g := Nat.eq_of_mul_eq_mul_left hb ((prod k).trans (prod 0).symm)
  have hpos := Nat.gcd_pos_of_pos_right a (show 0 < m+0*T by omega)
  have hne := never 0
  have dv (k : ℕ) : g ∣ m+k*T := same k ▸ Nat.gcd_dvd_right _ _
  have d0 : g ∣ m := by simpa using dv 0
  have d1 : g ∣ m+T := by simpa using dv 1
  exact ⟨g,by dsimp [g]; omega,(Nat.dvd_add_iff_right d0).mpr d1,same,(prod 0).symm⟩

private theorem reset_alignment {R T m a b u : ℕ} (h : Step R T m a (T*u) b 0)
    (ht : 0 < T) (hm : 2 ≤ m) (hu : 0 < u) : a=m*u ∧ b=u := by
  let e : ℤ := (a:ℤ)-(m*u:ℕ)
  have aligned : a=m*u := by
    by_contra hn
    have he : e ≠ 0 := by dsimp [e]; omega
    have ep : 0 < e.natAbs := by by_contra! hzero; exact he (Int.natAbs_eq_zero.mp (by omega))
    let k := b*e.natAbs+b+1
    let g := (a+k*(T*u)).gcd (m+k*T)
    have ga : g ∣ a+k*(T*u) := Nat.gcd_dvd_left _ _
    have gm : g ∣ m+k*T := Nat.gcd_dvd_right _ _
    have ge : g ∣ e.natAbs := by
      apply Int.natCast_dvd.mp
      have eq : e=(a+k*(T*u):ℕ)-((m+k*T)*u:ℕ) := by dsimp [e]; ring
      rw [eq]
      exact dvd_sub (Int.natCast_dvd_natCast.mpr ga) (Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_left gm u))
    have small := Nat.mul_le_mul_left b (Nat.le_of_dvd ep ge)
    have big := Nat.le_mul_of_pos_right k (Nat.mul_pos ht hu)
    have law : b=update R (a+k*(T*u)) (m+k*T) := by simpa using h.law k
    by_cases h1 : g=1
    · rw [update,if_pos h1] at law
      dsimp [k] at big law
      omega
    · have eq : b*g=a+k*(T*u) := by rw [law]; exact div_update h1
      dsimp [k] at big eq
      omega
  have law : b=update R a m := by simpa using h.law 0
  have hg : a.gcd m=m := by simp [aligned]
  rw [update,if_neg (by omega),hg,aligned,Nat.mul_div_cancel_left _ (by omega)] at law
  exact ⟨aligned,law⟩

private theorem lift_step {R K T i a u b v : ℕ}
    (h : Step R T (K*T+i) a (T*u) b (T*v)) (ht : 0 < T) (hm : 2 ≤ K*T+i) (hb : 0 < b) :
    Rule R i (extrap a K T u) u (extrap b K T v) v := by
  by_cases hv : 0 < v
  · rcases branches h (by omega) hb (Nat.mul_pos ht hv) with hall|⟨g,hg,hd,hgs,hval⟩
    · have law (k : ℕ) : b+k*(T*v)=a+k*(T*u)+(K*T+i+k*T)+R := by
        rw [h.law,update,if_pos (hall k)]
      have h0 := law 0
      have h1 := law 1
      simp only [zero_mul,one_mul,add_zero] at h0 h1
      have hu : v=u+1 := Nat.eq_of_mul_eq_mul_left ht (by rw [Nat.mul_add,Nat.mul_one]; omega)
      apply Rule.add (specialize_gcd (by decide) (one_dvd _) hall) hu
      dsimp [extrap]; rw [h0,hu]; push_cast; ring
    · have h0 := hval 0
      have h1 := hval 1
      simp only [zero_mul,one_mul,add_zero] at h0 h1
      have hu : u=g*v := Nat.eq_of_mul_eq_mul_left ht (by nlinarith [h0,h1])
      apply Rule.div g hg (specialize_gcd (by omega) hd hgs) hu
      dsimp [extrap]; rw [h0,hu]; push_cast; ring
  · have hv0 : v=0 := by omega
    subst v
    simp only [Nat.mul_zero] at h
    by_cases hu : u=0
    · subst u
      simp only [Nat.mul_zero] at h
      obtain ⟨g,hg,hd,hgs,hval⟩ := flat_to_flat h ht (by omega) hb
      apply Rule.div g hg (specialize_gcd (by omega) hd (by simpa using hgs)) (by simp)
      dsimp [extrap]; rw [hval]; push_cast; ring
    · obtain ⟨ha,hb'⟩ := reset_alignment h ht hm (by omega)
      exact Rule.reset (by omega) (by dsimp [extrap]; rw [ha]; push_cast; ring) rfl (by simp [extrap,hb'])

/-- For any eventual affine period in the original sequence with R ≥ 4,
some residue class has a nonintegral slope per unit index. The lag, onset,
starting value and parameter are all unbounded. -/
theorem nonintegral_increment (R initial T N : ℕ) (hr : 4 ≤ R) (hi : 0 < initial) (ht : 0 < T)
    (aff : ∀ n ≥ N, sequence R initial (n+2*T)+sequence R initial n=2*sequence R initial (n+T)) :
    ∃ n ≥ N, ¬ T ∣ sequence R initial (n+T)-sequence R initial n := by
  by_contra! integral
  let K := N+3
  let b := K*T-2
  have covered : N+2 ≤ K*T := by have := Nat.le_mul_of_pos_right K ht; dsimp [K] at *; omega
  have bN : N ≤ b := by dsimp [b]; omega
  let f := sequence R initial
  let a (i : ℕ) := f (b+i)
  let u (i : ℕ) := (f (b+i+T)-a i)/T
  have du (i : ℕ) : T*u i=f (b+i+T)-a i := Nat.mul_div_cancel' (integral (b+i) (by omega))
  have line (i k : ℕ) : f (b+i+k*T)=a i+k*(T*u i) := by
    rw [du]
    simpa only [a,zero_mul,one_mul,add_zero] using line_of_second_difference (fun j => f (b+i+j*T)) (by
      intro j
      rw [show b+i+(j+2)*T=b+i+j*T+2*T by ring,show b+i+(j+1)*T=b+i+j*T+T by ring]
      exact aff _ (by omega)) k
  have base (i k : ℕ) : a (i+k*T)=a i+k*(T*u i) := by
    change f (b+(i+k*T))=_
    rw [←Nat.add_assoc,line]
  have shift (i : ℕ) : a (i+T)=a i+T*u i := by simpa using base i 1
  have cycle (i : ℕ) : u (i+T)=u i := by
    have h1 := shift (i+T)
    have h2 := base i 2
    rw [shift i] at h1
    rw [show i+T+T=i+2*T by omega] at h1
    exact Nat.eq_of_mul_eq_mul_left ht (by omega)
  let o : Orbit R T := {
    x := fun i => extrap (a i) K T (u i)
    u := u
    cycle := cycle
    shift := by intro i; rw [cycle,shift]; dsimp [extrap]; ring
    flatpos := by
      intro i hu
      have hp := positive_value R initial hi (b+i)
      change 0 < extrap (sequence R initial (b+i)) K T (u i)
      simp [extrap,hu,hp]
    law := by
      intro i
      apply lift_step (K:=K) (T:=T) _ ht (by omega) (positive_value R initial hi _)
      constructor
      intro k
      rw [← line (i+1) k,← line i k]
      have ix : b+(i+1)+k*T=(b+i+k*T)+1 := by omega
      have mod_eq : K*T+i+k*T=(b+i+k*T)+2 := by dsimp [b]; omega
      rw [ix,mod_eq]
      rfl }
  exact no_orbit hr ht o

end A262922Integral

namespace A262922Periods

open A262922Odd A262922Integral OMA.S_oeis_a262922

/-- Consecutive growing residue classes of an affine tail. The increment is per period. -/
structure Tail (R T M : ℕ) where
  value : ℕ → ℕ
  inc : ℕ → ℕ
  value_pos : ∀ i, 0 < value i
  per : ∀ i, inc (i+T) = inc i
  step : ∀ i, Step R T (M+i) (value i) (inc i) (value (i+1)) (inc (i+1))

theorem Tail.move {R T M : ℕ} (s : Tail R T M) (hm : 0 < M) (i : ℕ) (hq : 0 < s.inc (i+1)) :
    (s.inc (i+1) = s.inc i+T ∧ ∀ k, (s.value i+k*s.inc i).gcd (M+i+k*T) = 1) ∨
    ∃ g, 1 < g ∧ g ∣ T ∧ s.inc i = g*s.inc (i+1) ∧
      ∀ k, (s.value i+k*s.inc i).gcd (M+i+k*T) = g := by
  rcases branches (s.step i) (by omega) (s.value_pos _) hq with hall | ⟨g,hg,hT,hall,hval⟩
  · left
    refine ⟨?_,hall⟩
    have law (k : ℕ) : s.value (i+1)+k*s.inc (i+1)=s.value i+k*s.inc i+(M+i+k*T)+R := by
      rw [(s.step i).law,update,if_pos (hall k)]
    have h0 := law 0
    have h1 := law 1
    simp only [zero_mul,one_mul,add_zero] at h0 h1
    omega
  · right
    refine ⟨g,hg,hT,?_,hall⟩
    have h0 := hval 0
    have h1 := hval 1
    simp only [zero_mul,one_mul,add_zero] at h0 h1
    nlinarith [h0,h1]

private theorem hit_prime {p u : ℕ} (hp : p.Prime) (hu : ¬ p ∣ u) (a : ℕ) :
    ∃ k, p ∣ a+k*u := by
  let : Fact p.Prime := ⟨hp⟩
  let z := -(a:ZMod p)/(u:ZMod p)
  have hunit : (u:ZMod p) ≠ 0 := fun h => hu ((ZMod.natCast_eq_zero_iff ..).mp h)
  use z.val
  apply (ZMod.natCast_eq_zero_iff ..).mp
  rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val]
  dsimp [z]
  rw [div_mul_cancel₀ _ hunit,add_neg_cancel]

theorem Tail.prime_dvd {R T M : ℕ} (s : Tail R T M) (hm : 0 < M)
    (pos : ∀ i, 0 < s.inc i) {p : ℕ} (hp : p.Prime) (hT : p ∣ T) (i : ℕ) : p ∣ s.inc i := by
  by_contra hn
  have prop (j : ℕ) (hj : ¬ p ∣ s.inc j) :
      (¬ p ∣ s.inc (j+1)) ∧ ∀ k, ¬ p ∣ (s.value j+k*s.inc j).gcd (M+j+k*T) := by
    rcases s.move hm j (pos _) with ⟨h,hs⟩ | ⟨g,_,_,h,hs⟩
    · refine ⟨fun hnext => hj ((Nat.dvd_add_iff_left hT).mpr (h ▸ hnext)),?_⟩
      intro k; rw [hs]; exact hp.not_dvd_one
    · refine ⟨fun hnext => hj (h ▸ dvd_mul_of_dvd_right hnext g),?_⟩
      intro k; rw [hs]; exact fun hpg => hj (h ▸ dvd_mul_of_dvd_left hpg _)
  have stays (k : ℕ) : ¬ p ∣ s.inc (i+k) := by
    induction k with
    | zero => simpa using hn
    | succ k ih => exact (prop _ ih).1
  let k := (M+i)*(p-1)
  have align : M+(i+k)=(M+i)*p := by
    dsimp [k]
    have he : p-1+1=p := by have := hp.pos; omega
    conv => rhs; rw [←he,Nat.mul_add,Nat.mul_one]
    omega
  obtain ⟨l,hl⟩ := hit_prime hp (stays k) (s.value (i+k))
  have hm' : p ∣ M+(i+k)+l*T := by rw [align]; exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right hT _)
  exact (prop _ (stays k)).2 l (Nat.dvd_gcd hl hm')

def model (R initial T N : ℕ) (hi : 0 < initial)
    (aff : ∀ n ≥ N, sequence R initial (n+2*T)+sequence R initial n=2*sequence R initial (n+T)) :
    Tail R T (N+2) := by
  let f := sequence R initial
  let a (i : ℕ) := f (N+i)
  let u (i : ℕ) := f (N+i+T)-a i
  have line (i k : ℕ) : f (N+i+k*T)=a i+k*u i := by
    simpa only [a,u,zero_mul,one_mul,add_zero] using line_of_second_difference (fun j => f (N+i+j*T)) (by
      intro j
      rw [show N+i+(j+2)*T=N+i+j*T+2*T by ring,show N+i+(j+1)*T=N+i+j*T+T by ring]
      exact aff _ (by omega)) k
  have shift (i : ℕ) : a (i+T)=a i+u i := by simpa [a,Nat.add_assoc] using line i 1
  exact {
    value := a, inc := u, value_pos := fun i => positive_value R initial hi (N+i)
    per := by
      intro i
      have h := shift (i+T)
      rw [shift i] at h
      have h₂ := line i 2
      change f (N+(i+T+T))=a i+u i+u (i+T) at h
      rw [show N+(i+T+T)=N+i+2*T by omega,h₂] at h
      omega
    step := fun i => ⟨by
      intro k
      rw [←line (i+1) k,←line i k,show N+(i+1)+k*T=(N+i+k*T)+1 by omega,
        show N+2+i+k*T=(N+i+k*T)+2 by omega]
      rfl⟩ }

end A262922Periods

namespace A262922Shifts

open A262922Odd A262922Integral A262922Periods OMA.S_oeis_a262922

private structure Data (R T M : ℕ) extends Tail R T M where
  pos : ∀ i, 0 < inc i
  shift : ∀ i, value (i+T) = value i + inc i

private def factor {R T M : ℕ} (s : Data R T M) (i : ℕ) := (s.value i).gcd (M+i)

private theorem moves {R T M : ℕ} (s : Data R T M) (hm : 0 < M) (i : ℕ) :
    (∀ k, (s.value i+k*s.inc i).gcd (M+i+k*T) = factor s i) ∧ factor s i ∣ T ∧
    ((factor s i = 1 ∧ s.value (i+1) = s.value i+(M+i)+R ∧ s.inc (i+1) = s.inc i+T) ∨
     (1 < factor s i ∧ s.value i = factor s i*s.value (i+1) ∧
      s.inc i = factor s i*s.inc (i+1))) := by
  have h0 : s.value (i+1) = update R (s.value i) (M+i) := by simpa using (s.step i).law 0
  rcases s.toTail.move hm i (s.pos _) with ⟨hu,hall⟩ | ⟨g,hg,hd,hu,hall⟩
  · have he : factor s i = 1 := by simpa [factor] using hall 0
    have he' : (s.value i).gcd (M+i) = 1 := he
    exact ⟨he ▸ hall, he ▸ one_dvd _, Or.inl ⟨he, by simpa [update,he'] using h0,hu⟩⟩
  · have he : factor s i = g := by simpa [factor] using hall 0
    refine ⟨he ▸ hall,he ▸ hd,Or.inr ⟨he ▸ hg,?_,he ▸ hu⟩⟩
    have hh := div_update (R:=R) (x:=s.value i) (m:=M+i) (show (s.value i).gcd (M+i) ≠ 1 by
      change factor s i ≠ 1; omega)
    rw [← h0] at hh
    rw [mul_comm]; exact hh.symm

private theorem odd_factor_impossible {R T M : ℕ} (s : Data R T M) (hm : 0 < M)
    (hmT : T ∣ M) (heven : 2 ∣ M) (odd : ∀ i, ¬ 2 ∣ factor s i) : False := by
  have inp (i : ℕ) (h : 2 ∣ M+i) : s.value i % 2 = 1 := by
    have hh : ¬ 2 ∣ s.value i := fun ha => odd i (Nat.dvd_gcd ha h)
    omega
  have pres (i : ℕ) (h : (M+i+R)%2=0) : s.value (i+1)%2=s.value i%2 := by
    rcases (moves s hm i).2.2 with ⟨_,hv,_⟩ | ⟨_,hv,_⟩
    · omega
    · have hg : factor s i%2=1 := by have := odd i; omega
      conv_rhs => rw [hv,Nat.mul_mod,hg,one_mul,Nat.mod_mod]
  have div_i (i : ℕ) : factor s i ∣ i :=
    (Nat.dvd_add_iff_right (dvd_trans (moves s hm i).2.1 hmT)).mpr (Nat.gcd_dvd_right ..)
  have g1 : factor s 1=1 := Nat.dvd_one.mp (div_i 1)
  have g2 : factor s 2=1 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp (div_i 2) with h|h
    · exact h
    · exact False.elim (odd 2 (by rw [h]))
  have v2 := inp 2 (by omega)
  by_cases hr : R%2=0
  · have v0 := inp 0 (by omega)
    have v1 := pres 0 (by omega)
    change s.value 1%2=s.value 0%2 at v1
    rcases (moves s hm 1).2.2 with ⟨_,hv,_⟩ | ⟨hh,_⟩
    · change s.value 2=s.value 1+(M+1)+R at hv
      omega
    · omega
  · have v4 := inp 4 (by omega)
    have v3 := pres 3 (by omega)
    change s.value 4%2=s.value 3%2 at v3
    rcases (moves s hm 2).2.2 with ⟨_,hv,_⟩ | ⟨hh,_⟩
    · change s.value 3=s.value 2+(M+2)+R at hv
      omega
    · omega

/-- A deficient prime power has the same exact valuation in every increment. -/
private theorem common_prime {R T M : ℕ} (s : Data R T M) (ht : 0 < T) (hm : 0 < M)
    (hmT : T ∣ M) (bad : ∃ i, ¬ T ∣ s.inc i) :
    ∃ p e, p.Prime ∧ 3 ≤ p ∧ 1 ≤ e ∧ p^(e+1) ∣ T ∧
      (∀ i, p^e ∣ s.inc i) ∧ (∀ i, ¬ p^(e+1) ∣ s.inc i) ∧ (∀ i, ¬ p ∣ factor s i) := by
  classical
  let P (e : ℕ) := ∃ p i, Nat.Prime p ∧ p^(e+1) ∣ T ∧ ¬ p^(e+1) ∣ s.inc i
  have ex : ∃ e, P e := by
    obtain ⟨i,hi⟩ := bad
    have hh := mt (Nat.factorization_le_iff_dvd ht.ne' (s.pos i).ne').mp hi
    change ¬ ∀ p, T.factorization p ≤ (s.inc i).factorization p at hh
    push Not at hh
    obtain ⟨p,hp⟩ := hh
    have pr : p.Prime := by
      by_contra h
      rw [Nat.factorization_eq_zero_of_not_prime T h] at hp
      omega
    exact ⟨_,p,i,pr,(pr.pow_dvd_iff_le_factorization ht.ne').mpr hp,
      fun h => Nat.not_succ_le_self _ ((pr.pow_dvd_iff_le_factorization (s.pos i).ne').mp h)⟩
  let e := Nat.find ex
  obtain ⟨p,i,pr,hT,hi⟩ : P e := Nat.find_spec ex
  have small (j : ℕ) : p^e ∣ s.inc j := by
    cases he : e with
    | zero => simp
    | succ v =>
      by_contra h
      exact (Nat.find_min ex (show v < e by omega)) ⟨p,j,pr, dvd_trans
        (pow_dvd_pow p (show v+1 ≤ e+1 by omega)) hT,h⟩
  have next (j : ℕ) (h : ¬ p^(e+1) ∣ s.inc j) : ¬ p^(e+1) ∣ s.inc (j+1) := by
    rcases (moves s hm j).2.2 with ⟨_,_,hu⟩ | ⟨_,_,hu⟩
    · rw [hu]; exact fun hh => h ((Nat.dvd_add_iff_left hT).mpr hh)
    · exact fun hh => h (hu ▸ dvd_mul_of_dvd_right hh _)
  have future (k : ℕ) : ¬ p^(e+1) ∣ s.inc (i+k) := by
    induction k with
    | zero => simpa using hi
    | succ k ih => exact next _ ih
  have periodic (j k : ℕ) : s.inc (j+k*T)=s.inc j := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul,← Nat.add_assoc,s.per,ih]
  have large (j : ℕ) : ¬ p^(e+1) ∣ s.inc j := by
    have hle := Nat.le_mul_of_pos_right i ht
    have h := future (j+i*T-i)
    rw [show i+(j+i*T-i)=j+i*T by omega,periodic] at h
    exact h
  have unit (j : ℕ) : ¬ p ∣ factor s j := by
    intro hd
    rcases (moves s hm j).2.2 with ⟨h,_,_⟩ | ⟨_,_,hu⟩
    · exact pr.not_dvd_one (h ▸ hd)
    · apply large j
      rw [hu,pow_succ,mul_comm (p^e)]
      exact Nat.mul_dvd_mul hd (small _)
  have hpT : p ∣ T := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero e)) hT
  have he : 1 ≤ e := by
    by_contra! hz
    have z : e=0 := by omega
    exact large 0 (by simpa [z] using s.toTail.prime_dvd hm s.pos pr hpT 0)
  have h3 : 3 ≤ p := by
    have h2 := pr.two_le
    by_contra! hn
    have h : p=2 := by omega
    subst p
    exact odd_factor_impossible s hm hmT (dvd_trans hpT hmT) unit
  exact ⟨p,e,pr,h3,he,hT,small,large,unit⟩

private theorem align {L d : ℕ} (hd : 0 < d) (cop : L.Coprime d) (c : ℕ) :
    ∃ k, d ∣ c+k*L := by
  let : NeZero d := ⟨hd.ne'⟩
  let z : ZMod d := -(c : ZMod d) * (L : ZMod d)⁻¹
  use z.val
  apply (ZMod.natCast_eq_zero_iff ..).mp
  rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val]
  dsimp [z]
  rw [mul_assoc,mul_comm (L : ZMod d)⁻¹,ZMod.coe_mul_inv_eq_one L cop,mul_one,add_neg_cancel]

/-- Testing a common divisor on one genuine term of the progression realizes
the gcd of the extrapolated integer at the translated modulus, even at zero. -/
private theorem transfer {a v c H i g p e : ℕ} (hp : p.Prime)
    (hc : ¬ p ∣ c) (hv : ¬ p ∣ v) (hg : ¬ p ∣ g) (gp : 0 < g)
    (allk : ∀ k, (a+k*(p^e*v)).gcd (i+(c+k*p^(e+1))*H)=g) :
    (↑p*(a:ℤ)-(c:ℤ)*v).natAbs.gcd i = g := by
  let y : ℤ := ↑p*(a:ℤ)-(c:ℤ)*v
  have py : ¬ p ∣ y.natAbs := by
    intro h
    have h1 := Int.natCast_dvd.mpr h
    have h2 : (p:ℤ) ∣ (p:ℤ)*a := dvd_mul_right _ _
    have h3 : (p:ℤ) ∣ (c:ℤ)*v := by
      rw [show (c:ℤ)*v=(p:ℤ)*a-y by dsimp [y]; ring]
      exact dvd_sub h2 h1
    have h4 : p ∣ c*v := by exact_mod_cast h3
    exact (hp.dvd_mul.mp h4).elim hc hv
  have test (d : ℕ) (hd : 0 < d) (pd : ¬ p ∣ d) :
      d ∣ g ↔ d ∣ y.natAbs.gcd i := by
    have co := hp.coprime_iff_not_dvd.mpr pd
    obtain ⟨k,hk⟩ := align hd (co.pow_left (e+1)) c
    let w := c+k*p^(e+1)
    let x := a+k*(p^e*v)
    have dw : d ∣ w := hk
    have hY : (↑p:ℤ)*x=y+(w:ℤ)*v := by dsimp [w,x,y]; rw [pow_succ]; ring
    have dwv : (d:ℤ) ∣ (w:ℤ)*v := dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr dw) _
    have cx : d ∣ x ↔ d ∣ y.natAbs := by
      rw [← Int.natCast_dvd]
      constructor
      · intro dx
        have dd : (d:ℤ) ∣ (p:ℤ)*x := dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr dx) _
        rw [hY] at dd
        rw [show y=y+(w:ℤ)*v-(w:ℤ)*v by ring]
        exact dvd_sub dd dwv
      · intro dy
        have hh := dvd_add dy dwv
        rw [← hY] at hh
        apply co.symm.dvd_of_dvd_mul_left
        exact_mod_cast hh
    have cm : d ∣ i+w*H ↔ d ∣ i := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left dw H)).symm
    rw [← allk k]
    change d ∣ x.gcd (i+w*H) ↔ _
    rw [Nat.dvd_gcd_iff,Nat.dvd_gcd_iff,cx,cm]
  have yz : 0 < y.natAbs := Nat.pos_of_ne_zero (fun h => py (h ▸ dvd_zero _))
  exact Nat.dvd_antisymm
    ((test _ (Nat.gcd_pos_of_pos_left _ yz) (fun h => py (dvd_trans h (Nat.gcd_dvd_left ..)))).mpr dvd_rfl)
    ((test _ gp hg).mp dvd_rfl)

private def Law (p R : ℕ) (y : ℕ → ℤ) : Prop := ∀ i,
  let g := (y i).natAbs.gcd i
  (g = 1 ∧ y (i+1)=y i+p*((i:ℤ)+R)) ∨ (1 < g ∧ y i=(g:ℤ)*y (i+1))

private def numerator (a v : ℕ → ℕ) (p L H K j i : ℕ) : ℤ :=
  (p:ℤ)*a (i+j*H)-(K*L+j:ℕ)*v (i+j*H)

private theorem translated {R T K p e H : ℕ} (s : Data R T (K*T)) (hm : 0 < K*T)
    (hp : p.Prime) (ht : T=p^(e+1)*H) {v : ℕ → ℕ}
    (scale : ∀ i, s.inc i=p^e*v i) (unit : ∀ i, ¬ p ∣ v i)
    (ug : ∀ i, ¬ p ∣ factor s i) (j : ℕ) (hj : ¬ p ∣ j) :
    Law p R (numerator s.value v p (p^(e+1)) H K j) := by
  intro i
  let t := i+j*H
  let c := K*p^(e+1)+j
  have pc : ¬ p ∣ c := by
    have hd : p ∣ K*p^(e+1) := dvd_mul_of_dvd_right (dvd_pow_self _ (Nat.succ_ne_zero e)) _
    exact fun h => hj ((Nat.dvd_add_iff_right hd).mpr h)
  have eqg := transfer (a:=s.value t) (H:=H) (i:=i) hp pc (unit t) (ug t)
    (Nat.gcd_pos_of_pos_left _ (s.value_pos t)) (e:=e) (by
      intro k
      rw [← scale,show i+(c+k*p^(e+1))*H=K*T+t+k*T by dsimp [t,c]; rw [ht]; ring]
      exact (moves s hm t).1 k)
  change ( (numerator s.value v p (p^(e+1)) H K j i).natAbs.gcd i = 1 ∧ _) ∨
    (1 < (numerator s.value v p (p^(e+1)) H K j i).natAbs.gcd i ∧ _)
  change (numerator s.value v p (p^(e+1)) H K j i).natAbs.gcd i = factor s t at eqg
  rw [eqg]
  have it : i+1+j*H=t+1 := by dsimp [t]; omega
  have hpos : 0 < p^e := pow_pos hp.pos _
  rcases (moves s hm t).2.2 with ⟨one,ha,hu⟩ | ⟨big,ha,hu⟩
  · left
    refine ⟨one,?_⟩
    have hv : v (t+1)=v t+p*H := by
      apply Nat.eq_of_mul_eq_mul_left hpos
      rw [← scale,hu,scale t,Nat.mul_add,ht,pow_succ]; ring
    simp only [numerator,it]
    change (p:ℤ)*s.value (t+1)-(c:ℕ)* (v (t+1):ℤ)=
      (p:ℤ)*s.value t-(c:ℕ)*(v t:ℤ)+p*((i:ℤ)+R)
    rw [ha,hv]
    have htz : (T:ℤ)=(p:ℤ)^(e+1)*H := by exact_mod_cast ht
    dsimp [t,c]; rw [htz,pow_succ]; ring
  · right
    refine ⟨big,?_⟩
    have hv : v t=factor s t*v (t+1) := by
      apply Nat.eq_of_mul_eq_mul_left hpos
      rw [← scale,hu,scale (t+1)]; ring
    simp only [numerator,it]
    change (p:ℤ)*s.value t-(c:ℕ)*(v t:ℤ) =
      (factor s t:ℤ)*((p:ℤ)*s.value (t+1)-(c:ℕ)*(v (t+1):ℤ))
    rw [ha,hv]; push_cast; ring

private def seeds (p R : ℕ) : Finset ℤ := {-1,1,(p:ℤ)*R-1,(p:ℤ)*R+1}

private theorem seed {p R : ℕ} {y : ℕ → ℤ} (h : Law p R y) : y 1 ∈ seeds p R := by
  have hh := h 0
  simp only [Nat.gcd_zero_right,Nat.cast_zero,zero_add] at hh
  simp only [seeds,Finset.mem_insert,Finset.mem_singleton]
  rcases Int.natAbs_eq (y 0) with pos|neg <;> rcases hh with ⟨hg,hy⟩ | ⟨hg,hy⟩
  · omega
  · have := mul_left_cancel₀ (a:=(↑(y 0).natAbs:ℤ)) (by omega)
        (b:=1) (c:=y 1) (by rw [mul_one,← hy]; omega)
    omega
  · omega
  · have := mul_left_cancel₀ (a:=(↑(y 0).natAbs:ℤ)) (by omega)
        (b:=-1) (c:=y 1) (by rw [mul_neg_one,← hy]; omega)
    omega

private theorem deterministic {p R : ℕ} {x y : ℕ → ℤ}
    (hx : Law p R x) (hy : Law p R y) (eq : x 1=y 1) (k : ℕ) : x (1+k)=y (1+k) := by
  induction k with
  | zero => exact eq
  | succ k ih =>
    have a := hx (1+k)
    have b := hy (1+k)
    dsimp only at a b
    rw [ih] at a
    rcases a with ⟨hg,hv⟩ | ⟨hg,hv⟩ <;> rcases b with ⟨hg',hv'⟩ | ⟨hg',hv'⟩
    · exact hv.trans hv'.symm
    · omega
    · omega
    · exact mul_left_cancel₀ (by exact_mod_cast (show ((y (1+k)).natAbs.gcd (1+k)) ≠ 0 by omega)) (hv.symm.trans hv')

private theorem collision {R p L : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (bound : p^2 ≤ L)
    (y : ℕ → ℕ → ℤ) (law : ∀ j, ¬ p ∣ j → Law p R (y j)) :
    ∃ j l, j < l ∧ l < L ∧ ∀ k, y j (1+k)=y l (1+k) := by
  let J : Finset ℕ := {1,2,p+1,p+2,2*p+1}
  have size : J.card=5 := by
    dsimp [J]
    repeat rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert,Finset.mem_singleton]; omega)]
    rfl
  have member (j : ℕ) (h : j ∈ J) : ¬ p ∣ j ∧ j < L := by
    have h1 := hp.not_dvd_one
    have h2 : ¬ p ∣ 2 := fun h => (by omega : ¬ p ≤ 2) (Nat.le_of_dvd (by decide) h)
    have hl : 2*p+1 < L := by nlinarith [Nat.mul_le_mul_left p h3]
    have pp : p ∣ p := dvd_rfl
    have p2 : p ∣ 2*p := dvd_mul_left _ _
    simp only [J,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with h|h|h|h|h <;> subst j
    · exact ⟨h1,by omega⟩
    · exact ⟨h2,by omega⟩
    · exact ⟨fun hh => h1 ((Nat.dvd_add_iff_right pp).mpr hh),by omega⟩
    · exact ⟨fun hh => h2 ((Nat.dvd_add_iff_right pp).mpr hh),by omega⟩
    · exact ⟨fun hh => h1 ((Nat.dvd_add_iff_right p2).mpr hh),by omega⟩
  have hc : (seeds p R).card < J.card := by
    have hh : (seeds p R).card ≤ 4 := Finset.card_le_four
    omega
  obtain ⟨j,hj,l,hl,ne,eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc
    (f:=fun j => y j 1) (fun j hj => seed (law j (member j hj).1))
  have det := deterministic (law j (member j hj).1) (law l (member l hl).1) eq
  rcases lt_or_gt_of_ne ne with h|h
  · exact ⟨j,l,h,(member l hl).2,det⟩
  · exact ⟨l,j,h,(member j hj).2,fun k => (det k).symm⟩

private theorem shorten {R T K : ℕ} (s : Data R T (K*T)) (ht : 0 < T) (hm : 0 < K*T)
    (bad : ∃ i, ¬ T ∣ s.inc i) :
    ∃ r d, 0 < d ∧ d < T ∧ ∀ k,
      s.value (r+k) < s.value (r+k+d) ∧
      s.value (r+k+2*d)+s.value (r+k)=2*s.value (r+k+d) := by
  obtain ⟨p,e,hp,h3,he,hd,small,large,ug⟩ := common_prime s ht hm (dvd_mul_left ..) bad
  obtain ⟨H,hT⟩ := hd
  have Hpos : 0 < H := by
    by_contra! h
    have hz : H=0 := by omega
    have hzero : T=0 := by simpa [hz] using hT
    omega
  let v (i : ℕ) := s.inc i / p^e
  have scale (i : ℕ) : s.inc i=p^e*v i := (Nat.mul_div_cancel' (small i)).symm
  have vu (i : ℕ) : ¬ p ∣ v i := fun h => large i (by rw [pow_succ,scale i]; exact Nat.mul_dvd_mul_left _ h)
  have vp (i : ℕ) : 0 < v i := Nat.pos_of_ne_zero (fun h => vu i (h ▸ dvd_zero _))
  let Y := numerator s.value v p (p^(e+1)) H K
  have law := translated s hm hp hT scale vu ug
  obtain ⟨j,l,jl,lL,eq⟩ := collision hp h3 (Nat.pow_le_pow_right hp.pos (show 2 ≤ e+1 by omega)) Y law
  have lift (j i : ℕ) : Y j (i+T)=Y j i+(p:ℤ)*s.inc (i+j*H) := by
    have ix : i+T+j*H=i+j*H+T := by omega
    have vper (z : ℕ) : v (z+T)=v z := by dsimp [v]; rw [s.per]
    dsimp only [Y,numerator]
    rw [ix,vper,s.shift]; push_cast; ring
  have same (k : ℕ) : s.inc (1+k+j*H)=s.inc (1+k+l*H) := by
    have hh := eq (k+T)
    rw [← Nat.add_assoc,lift,lift,eq k] at hh
    have hpz : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    exact_mod_cast (mul_left_cancel₀ hpz (add_left_cancel hh))
  have vsame (k : ℕ) : v (1+k+j*H)=v (1+k+l*H) := by dsimp [v]; rw [same]
  let d := (l-j)*H
  have jh : j*H+d=l*H := by dsimp [d]; rw [← Nat.add_mul]; congr 1; omega
  have dp : 0 < d := Nat.mul_pos (by omega) Hpos
  have dt : d < T := by
    calc d = (l-j)*H := rfl
         _ < p^(e+1)*H := Nat.mul_lt_mul_of_pos_right (by omega) Hpos
         _ = T := hT.symm
  let r := 1+j*H
  have rel (k : ℕ) : (p:ℤ)*(s.value (r+k+d):ℤ)-(p:ℤ)*s.value (r+k)=
      ((l:ℤ)-j)*v (r+k) := by
    have hh := eq k
    dsimp only [Y,numerator] at hh
    rw [← vsame] at hh
    have t1 : 1+k+j*H=r+k := by dsimp [r]; omega
    have t2 : 1+k+l*H=r+k+d := by dsimp [r]; omega
    rw [t1,t2] at hh
    push_cast at hh
    linarith only [hh]
  refine ⟨r,d,dp,dt,fun k => ⟨?_,?_⟩⟩
  · have hh := rel k
    have jz : (j:ℤ)<l := by exact_mod_cast jl
    have hpos : 0 < ((l:ℤ)-j)*v (r+k) := mul_pos (sub_pos.mpr jz) (by exact_mod_cast vp _)
    have posp : (0:ℤ) < p := by exact_mod_cast hp.pos
    have hh' : (p:ℤ)*s.value (r+k) < p*s.value (r+k+d) := by linarith
    exact_mod_cast (lt_of_mul_lt_mul_left hh' (le_of_lt posp))
  · have h1 := rel k
    have h2 := rel (k+d)
    have veq := vsame k
    have ia : 1+k+j*H=r+k := by dsimp [r]; omega
    have ib : 1+k+l*H=r+(k+d) := by dsimp [r]; omega
    rw [ia,ib] at veq
    rw [← veq,show r+(k+d)+d=r+k+2*d by omega,show r+(k+d)=r+k+d by omega] at h2
    have hz : (p:ℤ)*((s.value (r+k+2*d):ℤ)+s.value (r+k))=p*(2*(s.value (r+k+d):ℤ)) := by
      linarith only [h1,h2]
    exact_mod_cast (mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0) hz)

/-- Every residue class of the given affine tail has positive period increment. -/
def Growing (f : ℕ → ℕ) (T : ℕ) : Prop := ∃ N, ∀ n ≥ N,
  f n < f (n+T) ∧ f (n+2*T)+f n=2*f (n+T)

/-- There is no all-growing eventual affine period, of any arithmetic form. -/
theorem no_growing_period (R initial : ℕ) (hr : 4 ≤ R) (hi : 0 < initial) (T : ℕ) :
    ¬ Growing (sequence R initial) T := by
  induction T using Nat.strong_induction_on with
  | h T ih =>
    rintro ⟨N,hyp⟩
    let f := sequence R initial
    have ht : 0 < T := by
      by_contra! hn
      have hz : T=0 := by omega
      have := (hyp N le_rfl).1
      simp [hz] at this
    let K := N+3
    let b := K*T-2
    have cover : N+2 ≤ K*T := by have := Nat.le_mul_of_pos_right K ht; dsimp [K] at *; omega
    have bN : N ≤ b := by dsimp [b]; omega
    have aff (n : ℕ) (h : b ≤ n) : f (n+2*T)+f n=2*f (n+T) := (hyp n (by omega)).2
    let q := model R initial T b hi aff
    have qm : K*T=b+2 := by dsimp [b]; omega
    let a (i : ℕ) := f (b+i)
    let u (i : ℕ) := f (b+i+T)-a i
    have qp (i : ℕ) : 0 < u i := Nat.sub_pos_of_lt (hyp _ (show N ≤ b+i by omega)).1
    let s : Data R T (K*T) := {
      value := a, inc := u, value_pos := q.value_pos, per := q.per
      step := fun i => qm.symm ▸ q.step i
      pos := qp
      shift := by
        intro i
        change f (b+(i+T))=f (b+i)+(f (b+i+T)-f (b+i))
        rw [← Nat.add_assoc]
        have := (hyp (b+i) (by omega)).1
        dsimp [f]; omega }
    obtain ⟨n,hn,nb⟩ := nonintegral_increment R initial T b hr hi ht aff
    have bad : ∃ i, ¬ T ∣ s.inc i := by
      use n-b
      change ¬ T ∣ f (b+(n-b)+T)-f (b+(n-b))
      rw [show b+(n-b)=n by omega]
      exact nb
    obtain ⟨r,d,_,ldt,hl⟩ := shorten s ht (by omega) bad
    apply ih d ldt
    use b+r
    intro n hn
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hn
    have hh := hl k
    change (f (b+(r+k)) < f (b+(r+k+d)) ∧
      f (b+(r+k+2*d))+f (b+(r+k))=2*f (b+(r+k+d))) at hh
    simpa only [hk,Nat.add_assoc] using hh

end A262922Shifts


namespace A262922PeriodicWord
open OMA.S_oeis_a262922

-- Parity lemmas from the merged A262922 reductions by @Air-crypto and @Takagi-Masao.
private theorem odd_before {a m : ℕ} (h : a.gcd m = 1) (hm : 2 ∣ m) : ¬ 2 ∣ a := by
  intro ha
  have h2 := Nat.dvd_gcd ha hm
  rw [h] at h2
  omega

private theorem hit_even {R u n : ℕ} (he : 2 ∣ n) :
    ¬ ((sequence R u n).gcd (n+2) = 1 ∧
       (sequence R u (n+1)).gcd (n+3) = 1 ∧
       (sequence R u (n+2)).gcd (n+4) = 1) := by
  rintro ⟨h0,h1,h2⟩
  have ha := odd_before h0 (by omega)
  have hc := odd_before h2 (by omega)
  have b : sequence R u (n+1) = sequence R u n + (n+2) + R := by
    rw [OMA.S_oeis_a262922.sequence, if_pos h0]
  have c : sequence R u (n+2) = sequence R u (n+1) + (n+3) + R := by
    rw [OMA.S_oeis_a262922.sequence, if_pos h1]
  omega

/-- A nonnegative integer magnitude which is repeatedly divided by a positive
integer, and arbitrarily late by at least two, must vanish on a tail. -/
private theorem eventually_zero {v g : ℕ → ℕ} {N : ℕ}
    (law : ∀ n ≥ N, v n = v (n+1) * g n)
    (pos : ∀ n, 0 < g n) (divides : ∀ b, ∃ n ≥ b, 1 < g n) :
    ∃ b ≥ N, ∀ n ≥ b, v n = 0 := by
  classical
  have hex : ∃ t, ∃ i ≥ N, v i = t := ⟨v N, N, le_rfl, rfl⟩
  obtain ⟨i, hi, hmin⟩ := Nat.find_spec hex
  have least (n : ℕ) (hn : N ≤ n) : v i ≤ v n := by
    rw [hmin]
    exact Nat.find_min' hex ⟨n, hn, rfl⟩
  have same (k : ℕ) : v (i+k) = v i := by
    induction k with
    | zero => simp
    | succ k ih =>
      have he := law (i+k) (by omega)
      have hd := Nat.le_mul_of_pos_right (v (i+k+1)) (pos (i+k))
      have hl := least (i+k+1) (by omega)
      change v (i+k+1) = v i
      omega
  have stable (n : ℕ) (hn : i ≤ n) : v n = v i := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact same k
  obtain ⟨n, hn, hg⟩ := divides i
  have he := law n (by omega)
  rw [stable n hn, stable (n+1) (by omega)] at he
  have hz : v i = 0 := by
    by_contra! h
    have := Nat.mul_lt_mul_of_pos_left hg (Nat.pos_of_ne_zero h)
    omega
  exact ⟨i, hi, fun n hn => (stable n hn).trans hz⟩

/-- The arithmetic obstruction concerns every positive starting value and even
a gcd word which is periodic only after some index. -/
theorem no_eventual_gcd_word (R u T N : ℕ) (hr : 4 ≤ R) (hu : 0 < u) (ht : 0 < T)
    (periodic : ∀ n ≥ N, (sequence R u (n+T)).gcd (n+T+2) =
      (sequence R u n).gcd (n+2)) : False := by
  let a := sequence R u
  let g (n : ℕ) := (a n).gcd (n+2)
  let E (n : ℕ) : ℤ := (a (n+2*T) : ℤ) + a n - 2 * a (n+T)
  have gp (n : ℕ) : 0 < g n := Nat.gcd_pos_of_pos_right _ (by omega)
  have per (n : ℕ) (h : N ≤ n) : g (n+T) = g n := periodic n h
  have addStep (n : ℕ) (h : g n = 1) : a (n+1) = a n + (n+2) + R := by
    change sequence R u (n+1) = _
    rw [OMA.S_oeis_a262922.sequence, if_pos h]
  have divStep (n : ℕ) (h : g n ≠ 1) : a (n+1) * g n = a n := by
    change sequence R u (n+1) * g n = _
    rw [OMA.S_oeis_a262922.sequence, if_neg h]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have law (n : ℕ) (hn : N ≤ n) : E n = E (n+1) * (g n : ℤ) := by
    have h1 := per n hn
    have h2 : g (n+2*T) = g n := by
      rw [show n+2*T=n+T+T by omega, per (n+T) (by omega), h1]
    dsimp only [E]
    rw [show n+1+2*T = n+2*T+1 by omega, show n+1+T=n+T+1 by omega]
    by_cases h : g n = 1
    · rw [addStep n h, addStep (n+T) (h1.trans h), addStep (n+2*T) (h2.trans h),h]
      push_cast
      ring
    · have h0 := divStep n h
      have ha := divStep (n+T) (h1 ▸ h)
      have hb := divStep (n+2*T) (h2 ▸ h)
      rw [h1] at ha
      rw [h2] at hb
      zify at h0 ha hb
      linear_combination -hb -h0 + 2*ha
  have big (b : ℕ) : ∃ n ≥ b, 1 < g n := by
    by_contra! h
    let j := 2*b
    have ones (i : ℕ) (hi : b ≤ i) : g i = 1 := by have := h i hi; have := gp i; omega
    exact hit_even (n:=j) (R:=R) (u:=u) (by dsimp [j]; omega)
      ⟨ones j (by dsimp [j]; omega), ones (j+1) (by dsimp [j]; omega),
       ones (j+2) (by dsimp [j]; omega)⟩
  obtain ⟨b,hb,vanish⟩ := eventually_zero (v:=fun n => (E n).natAbs)
    (g:=g) (N:=N) (fun n hn => by rw [law n hn, Int.natAbs_mul]; rfl) gp big
  have aff (n : ℕ) (hn : b ≤ n) : a (n+2*T) + a n = 2*a (n+T) := by
    have he := Int.natAbs_eq_zero.mp (vanish n hn)
    dsimp only [E] at he
    omega
  have increasing (n : ℕ) (hn : b ≤ n) : a n ≤ a (n+T) := by
    have hh := A262922.affine_of_second_differences aff hn 1
    simp only [one_mul] at hh
    omega
  classical
  have hex : ∃ t, ∃ i ≥ b, a i = t := ⟨a b, b, le_rfl, rfl⟩
  obtain ⟨j,hj,hmin⟩ := Nat.find_spec hex
  have gj : g j = 1 := by
    by_contra h
    have lo : a j ≤ a (j+1) := by
      rw [hmin]
      exact Nat.find_min' hex ⟨j+1, by omega, rfl⟩
    have hp := A262922Odd.positive_value R u hu (j+1)
    change 0 < a (j+1) at hp
    have hh := divStep j h
    have hg : 1 < g j := by have := gp j; omega
    have := Nat.mul_lt_mul_of_pos_left hg hp
    omega
  have hstart : a (j+1) < a (j+1+T) := by
    rw [show j+1+T = j+T+1 by omega, addStep j gj, addStep (j+T) ((per j (by omega)).trans gj)]
    have := increasing j hj
    omega
  have grow (k : ℕ) : a (j+1+k) < a (j+1+k+T) := by
    induction k with
    | zero => simpa using hstart
    | succ k ih =>
      let n := j+1+k
      change a n < a (n+T) at ih
      change a (n+1) < a (n+1+T)
      rw [show n+1+T=n+T+1 by omega]
      have hper := per n (by dsimp [n]; omega)
      by_cases hg : g n = 1
      · rw [addStep n hg, addStep (n+T) (hper.trans hg)]
        omega
      · have h0 := divStep n hg
        have h1 := divStep (n+T) (hper ▸ hg)
        rw [hper] at h1
        exact lt_of_mul_lt_mul_right (h0.trans_lt (ih.trans_eq h1.symm)) (Nat.zero_le _)
  apply A262922Shifts.no_growing_period R u hr hu T
  refine ⟨j+1, fun n hn => ⟨?_,aff n (by omega)⟩⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  exact grow k

end A262922PeriodicWord

theorem OMA.solution : OMA.R_oeis_a262922_R2.H1 := by
  intro R seed T hr ht hseed
  by_contra! h
  have hu : 0 < seed := by rcases hseed with h | h | h | h <;> omega
  exact A262922PeriodicWord.no_eventual_gcd_word R seed T 0 hr hu ht (fun n _ => h n)
