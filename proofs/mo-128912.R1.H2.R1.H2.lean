import OMAReductions.R_mo_128912_R1_H2_R1

section
/-! The calculus step in Poisson sharpness. A differential inequality for
the one-arm functions is integrated against harmonic weights. This is the
Duminil-Copin, Raoufi and Tassion sharpness argument for finite-range models. -/

namespace OMA.S_mo_128912.SharpCalculus

open Set Filter MeasureTheory
open scoped Topology

def total (u : ℕ → ℝ) (n : ℕ) : ℝ := 1 + ∑ j ∈ Finset.range n, u (j+1)

noncomputable def weighted (u : ℕ → ℝ) (n : ℕ) : ℝ := ∑ j ∈ Finset.range n, u (j+1)/(j+1:ℝ)

private theorem total_succ (u : ℕ → ℝ) (n : ℕ) : total u (n+1) = total u n + u (n+1) := by
  rw [total, Finset.sum_range_succ]; unfold total; ring

private theorem one_le_total {u : ℕ → ℝ} (hu : ∀ j, 0 ≤ u j) (n : ℕ) : 1 ≤ total u n := by
  unfold total
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => hu _))

/-- Replacing a discrete logarithm by its backward sum costs at most two,
because each summand lies in [0,1] and each partial sum starts at one. -/
theorem log_total_le {u : ℕ → ℝ} (hu : ∀ j, u j ∈ Icc (0:ℝ) 1) (n : ℕ) :
    Real.log (total u n) ≤ 2*∑ j ∈ Finset.range n, u (j+1)/total u (j+1) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have hs := one_le_total (fun j => (hu j).1) n
    have hsp : 0 < total u n := by linarith
    have hnp : 0 < total u (n+1) := lt_of_lt_of_le zero_lt_one (one_le_total (fun j => (hu j).1) _)
    have hratio := Real.log_le_sub_one_of_pos (div_pos hnp hsp)
    rw [Real.log_div hnp.ne' hsp.ne'] at hratio
    have he : total u (n+1)/total u n-1 = u (n+1)/total u n := by
      rw [total_succ]; field_simp; ring
    rw [he] at hratio
    have hterm : u (n+1)/total u n ≤ 2*(u (n+1)/total u (n+1)) := by
      rw [← mul_div_assoc,div_le_div_iff₀ hsp hnp,total_succ]
      have hb := (hu (n+1)).2.trans hs
      nlinarith [mul_le_mul_of_nonneg_left hb (hu (n+1)).1]
    rw [Finset.sum_range_succ]
    linarith

/-- Values and right derivatives on an intensity interval, in the finite
differential inequality produced by a randomized ring exploration. -/
structure Bounds (f df : ℕ → ℝ → ℝ) (a b C : ℝ) : Prop where
  c_pos : 0 < C
  unit_range : ∀ n t, t ∈ Icc a b → f n t ∈ Icc (0:ℝ) 1
  mono : ∀ n, MonotoneOn (f n) (Icc a b)
  continuous : ∀ n, ContinuousOn (f n) (Icc a b)
  right_deriv : ∀ n t, t ∈ Ico a b → HasDerivWithinAt (f n) (df n t) (Ici t) t
  differential : ∀ n : ℕ, 0 < n → ∀ t ∈ Ico a b,
    (n:ℝ)*f n t ≤ C * total (fun j => f j t) n * df n t

private theorem harmonic_lower_deriv {f df : ℕ → ℝ → ℝ} {a b C : ℝ} (h : Bounds f df a b C)
    (n : ℕ) {t : ℝ} (ht : t ∈ Ico a b) :
    Real.log (total (fun j => f j t) n) ≤ 2*C*weighted (fun j => df j t) n := by
  have ht' : t ∈ Icc a b := ⟨ht.1,ht.2.le⟩
  have hsum := log_total_le (fun j => h.unit_range j t ht') n
  unfold weighted
  rw [mul_assoc, Finset.mul_sum]
  apply hsum.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro j _
  have hpos := lt_of_lt_of_le zero_lt_one (one_le_total (fun k => (h.unit_range k t ht').1) (j+1))
  rw [← mul_div_assoc,div_le_div_iff₀ hpos (by positivity)]
  have hd := h.differential (j+1) (by omega) t ht
  push_cast at hd
  linarith [hd]

private theorem weighted_deriv {f df : ℕ → ℝ → ℝ} {a b C : ℝ} (h : Bounds f df a b C)
    (n : ℕ) {t : ℝ} (ht : t ∈ Ico a b) :
    HasDerivWithinAt (fun x => weighted (fun j => f j x) n)
      (weighted (fun j => df j t) n) (Ici t) t := by
  unfold weighted
  exact HasDerivWithinAt.fun_sum (fun j _ => (h.right_deriv (j+1) t ht).div_const _)

/-- Integration of the weighted differential inequality over [s,b] gives
a finite bound on the partial one-arm sum at the earlier parameter. -/
theorem log_total_integrated {f df : ℕ → ℝ → ℝ} {a b C : ℝ} (h : Bounds f df a b C)
    (n : ℕ) {s : ℝ} (hs : s ∈ Icc a b) :
    (b-s) * Real.log (total (fun j => f j s) n) ≤ 2*C*weighted (fun j => f j b) n := by
  let L := Real.log (total (fun j => f j s) n)
  let W := fun x => weighted (fun j => f j x) n
  let dw := fun x => weighted (fun j => df j x) n
  have hW : ContinuousOn W (Icc s b) := by
    apply continuousOn_finsetSum
    intro j _
    exact ((h.continuous (j+1)).mono (Set.Icc_subset_Icc hs.1 le_rfl)).div_const _
  have hds (x : ℝ) (hx : x ∈ Ico s b) : HasDerivWithinAt W (dw x) (Ici x) x :=
    weighted_deriv h n ⟨hs.1.trans hx.1,hx.2⟩
  have initial : (s-s)*L ≤ 2*C*W s := by
    have hw : 0 ≤ W s := Finset.sum_nonneg (fun j _ => div_nonneg (h.unit_range (j+1) s hs).1 (by positivity))
    rw [sub_self,zero_mul]; exact mul_nonneg (by linarith [h.c_pos]) hw
  have hbnd (x : ℝ) (hx : x ∈ Ico s b) : L ≤ 2*C*dw x := by
    have hx' : x ∈ Icc a b := ⟨hs.1.trans hx.1,hx.2.le⟩
    have hlo : 0 < total (fun j => f j s) n := lt_of_lt_of_le zero_lt_one (one_le_total (fun j => (h.unit_range j s hs).1) n)
    have hle : total (fun j => f j s) n ≤ total (fun j => f j x) n := by
      unfold total
      gcongr with j
      exact h.mono (j+1) hs hx' hx.1
    exact (Real.log_le_log hlo hle).trans (harmonic_lower_deriv h n ⟨hx'.1,hx.2⟩)
  apply image_le_of_deriv_right_le_deriv_boundary (f := fun x : ℝ => (x-s)*L)
    (f' := fun _ => L) (B := fun x => 2*C*W x) (B' := fun x => 2*C*dw x)
    (by fun_prop) (fun x _ => ?_) initial ((continuousOn_const).mul hW)
    (fun x hx => (hds x hx).const_mul _) hbnd (right_mem_Icc.mpr hs.2)
  simpa using (((hasDerivAt_id x).sub_const s).mul_const L).hasDerivWithinAt

end OMA.S_mo_128912.SharpCalculus
end

section
/-! Below the intensity where the limiting one-arm probability vanishes, a
sharp differential inequality gives exponential decay of the radius tail. -/

namespace OMA.S_mo_128912.SharpCalculus

open Set Filter
open scoped Topology

private theorem total_pos {u : ℕ → ℝ} (hu : ∀ j, 0 ≤ u j) (n : ℕ) : 0 < total u n := by
  unfold total
  positivity [Finset.sum_nonneg (fun i (_ : i ∈ Finset.range n) => hu (i+1))]

private theorem weighted_one (n : ℕ) : weighted (fun _ => 1) n = (harmonic n : ℝ) := by
  simp [weighted,harmonic,one_div]

/-- The logarithmically weighted means of a vanishing bounded sequence
have arbitrarily small logarithmic slope. -/
theorem weighted_vanishing {u : ℕ → ℝ} (hu : ∀ n, u n ∈ Icc (0:ℝ) 1)
    (hlim : Tendsto u atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, weighted u n ≤ K + η*(1+Real.log n) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hlim.eventually_lt_const hη)
  refine ⟨N,Nat.cast_nonneg _,fun n => ?_⟩
  have step : ∀ n : ℕ, weighted u n ≤ (min n N : ℕ) + η*weighted (fun _ => 1) n := by
    intro m
    induction m with
    | zero => simp [weighted]
    | succ m ih =>
      have he (v : ℕ → ℝ) : weighted v (m+1) = weighted v m + v (m+1)/(m+1:ℝ) := by
        simp [weighted,Finset.sum_range_succ]
      rw [he,he]
      by_cases hm : m < N
      · rw [min_eq_left (by omega : m+1 ≤ N),Nat.cast_succ]
        rw [min_eq_left hm.le] at ih
        have hp : u (m+1)/(m+1:ℝ) ≤ 1 := by
          apply (div_le_iff₀ (by positivity : 0 < (m+1:ℝ))).mpr
          have hb := (hu (m+1)).2
          linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
        have hx : 0 ≤ η*(1/(m+1:ℝ)) := by positivity
        linarith
      · rw [min_eq_right (by omega : N ≤ m+1)]
        rw [min_eq_right (by omega : N ≤ m)] at ih
        have hx := div_le_div_of_nonneg_right (hN (m+1) (by omega)).le (by positivity : 0 ≤ (m+1:ℝ))
        have eq : η/(m+1:ℝ) = η*(1/(m+1:ℝ)) := by ring
        linarith
  apply (step n).trans
  rw [weighted_one]
  exact add_le_add (by exact_mod_cast min_le_right n N)
    (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n) hη.le)

/-- At an intermediate intensity the sum of one-arm probabilities is at
most a constant times the square root of the observation radius. -/
theorem sqrt_total_of_vanishing {f df : ℕ → ℝ → ℝ} {a b C s : ℝ}
    (h : Bounds f df a b C) (hs : s ∈ Ico a b)
    (hlim : Tendsto (fun n => f n b) atTop (𝓝 0)) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 0 < n →
      total (fun j => f j s) n ≤ A*Real.sqrt n := by
  have hspan : 0 < b-s := sub_pos.mpr hs.2
  let η := (b-s)/(4*C)
  have hη : 0 < η := div_pos hspan (by linarith [h.c_pos])
  have hb : b ∈ Icc a b := ⟨hs.1.trans hs.2.le,le_rfl⟩
  obtain ⟨K,hK,hbound⟩ := weighted_vanishing (fun j => h.unit_range j b hb) hlim hη
  let M := 4*C*K/(b-s) + 1
  refine ⟨Real.exp (M/2),Real.exp_pos _,fun n hn => ?_⟩
  let S := total (fun j => f j s) n
  have hS : 0 < S := total_pos (fun j => (h.unit_range j s ⟨hs.1,hs.2.le⟩).1) n
  have hl := log_total_integrated h n ⟨hs.1,hs.2.le⟩
  have hraw := hl.trans (mul_le_mul_of_nonneg_left (hbound n) (by linarith [h.c_pos]))
  have he : 4*C*η = b-s := by dsimp [η]; field_simp [h.c_pos.ne']
  have hK' : (b-s)*(M-1) = 4*C*K := by dsimp [M]; field_simp [hspan.ne']; ring
  have hau : (b-s)*(2*Real.log S) ≤ (b-s)*(M+Real.log n) := by
    dsimp [S]
    nlinarith only [hraw,he,hK',congrArg (fun x : ℝ => x * Real.log n) he]
  have hlog : Real.log S ≤ M/2 + Real.log n/2 := by
    linarith [le_of_mul_le_mul_left hau hspan]
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hex := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log hS,Real.exp_add] at hex
  have hroot : Real.exp (Real.log n/2) = Real.sqrt n := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hnR]
    congr 1
    ring
  simpa [hroot] using hex


/-- Exponential comparison between two intensities. The integrating factor
continues to work when a finite-volume one-arm probability is zero. -/
theorem parameter_comparison {f df : ℕ → ℝ → ℝ} {a b C s t : ℝ}
    (h : Bounds f df a b C) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    (n : ℕ) (hn : 0 < n) :
    f n s ≤ Real.exp (-((n:ℝ)*(t-s)/(C*total (fun j => f j t) n))) := by
  let S := total (fun j => f j t) n
  let d := (n:ℝ)/(C*S)
  let g := fun x : ℝ => Real.exp ((s-x)*d)
  have ht : t ∈ Icc a b := ⟨has.trans hst,htb⟩
  have hs : s ∈ Icc a b := ⟨has,hst.trans htb⟩
  have hS : 0 < C*S := mul_pos h.c_pos (total_pos (fun j => (h.unit_range j t ht).1) n)
  have hg (x : ℝ) : HasDerivAt g ((-d)*g x) x := by
    have hd := (((hasDerivAt_id x).const_sub s).mul_const d).exp
    simpa [g,mul_comm] using hd
  have lower (x : ℝ) (hx : x ∈ Ico s t) : d*f n x ≤ df n x := by
    have hx' : x ∈ Ico a b := ⟨has.trans hx.1,hx.2.trans_le htb⟩
    have hx'' : x ∈ Icc a b := ⟨hx'.1,hx'.2.le⟩
    have hd := h.differential n hn x hx'
    have hdf : 0 ≤ df n x := by
      by_contra! hf
      have hneg := mul_neg_of_pos_of_neg (mul_pos h.c_pos
        (total_pos (fun j => (h.unit_range j x hx'').1) n)) hf
      linarith [mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) (h.unit_range n x hx'').1]
    have hle : total (fun j => f j x) n ≤ S := by
      dsimp [S,total]
      gcongr with j
      exact h.mono (j+1) hx'' ht hx.2.le
    have hcmp := hd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle h.c_pos.le) hdf)
    calc d*f n x = (n*f n x)/(C*S) := by dsimp [d]; ring
         _ ≤ df n x := (div_le_iff₀ hS).2 (by linarith)
  have hcomp : f n s ≤ g t * f n t := by
    have hgcont : ContinuousOn g (Icc s t) := fun x _ => (hg x).continuousAt.continuousWithinAt
    apply image_le_of_deriv_right_le_deriv_boundary (f := fun _ : ℝ => f n s)
      (f' := fun _ => 0) (B := fun x => g x*f n x)
      (B' := fun x => ((-d)*g x)*f n x+g x*df n x)
      continuousOn_const (fun x _ => (hasDerivAt_const x _).hasDerivWithinAt) (by simp [g])
      (hgcont.mul
        ((h.continuous n).mono (Icc_subset_Icc has htb)))
      (fun x hx => (hg x).hasDerivWithinAt.mul
        (h.right_deriv n x ⟨has.trans hx.1,hx.2.trans_le htb⟩))
      (fun x hx => ?_) (right_mem_Icc.mpr hst)
    have hnneg := mul_nonneg (Real.exp_pos ((s-x)*d)).le (sub_nonneg.mpr (lower x hx))
    dsimp only [g] at *
    linarith only [hnneg]
  have hu := (mul_le_mul_of_nonneg_left (h.unit_range n t ht).2 (Real.exp_pos ((s-t)*d)).le)
  change g t * f n t ≤ g t * 1 at hu
  have hh := hcomp.trans (by simpa only [mul_one] using hu)
  simpa only [g] using (hh.trans_eq (congrArg Real.exp (show (s-t)*d = -((n:ℝ)*(t-s)/(C*S)) by dsimp [d]; ring)))

end OMA.S_mo_128912.SharpCalculus
end

section
/-! Exponential radius decay from the one-arm differential inequality. -/

namespace OMA.S_mo_128912.SharpCalculus

open Set Filter
open scoped Topology

private theorem exp_sqrt_le_square {D : ℝ} (hD : 0 < D) (n : ℕ) (hn : 0 < n) :
    Real.exp (-(D*Real.sqrt n)) ≤ (24/D^4) * (1/(n:ℝ)^2) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs := Real.sq_sqrt hn'.le
  have hx : 0 < D*Real.sqrt n := mul_pos hD (Real.sqrt_pos.2 hn')
  have he := Real.pow_div_factorial_le_exp _ hx.le 4
  norm_num [Nat.factorial] at he
  rw [Real.exp_neg,← one_div]
  calc
    _ ≤ 1 / ((D*Real.sqrt n)^4 / 24) :=
      one_div_le_one_div_of_le (by positivity) he
    _ = (24/D^4) * (1/(n:ℝ)^2) := by
      have hf : (Real.sqrt n)^4 = (n:ℝ)^2 := by rw [show (4:ℕ) = 2*2 by decide,pow_mul,hs]
      rw [mul_pow,hf]
      ring

private theorem total_bound_of_squares {u : ℕ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hu : ∀ n : ℕ, 0 < n → u n ≤ L*(1/(n:ℝ)^2)) :
    ∃ B : ℝ, 0 < B ∧ ∀ n, total u n ≤ B := by
  let v := fun k : ℕ => 1/((k+1:ℕ):ℝ)^2
  have hv : Summable v := (summable_nat_add_iff (f := fun j : ℕ => 1/(j:ℝ)^2) 1).2
    (Real.summable_one_div_nat_pow.mpr (by norm_num))
  have hv0 (k : ℕ) : 0 ≤ v k := by dsimp [v]; positivity
  refine ⟨1+L*∑' k,v k,?_,fun n => ?_⟩
  · have hsum : 0 ≤ ∑' k, v k := tsum_nonneg hv0
    linarith [mul_nonneg hL hsum]
  · unfold total
    apply add_le_add_right
    calc
      _ ≤ ∑ j ∈ Finset.range n, L*v j := Finset.sum_le_sum (fun j _ => hu (j+1) (by omega))
      _ = L*∑ j ∈ Finset.range n, v j := (Finset.mul_sum _ _ _).symm
      _ ≤ L*∑' j,v j := mul_le_mul_of_nonneg_left (hv.sum_le_tsum _ (fun j _ => hv0 j)) hL

/-- The sharpness argument for subcritical parameters. Its inputs are finite
volume differentiability, the ring-exploration inequality, and vanishing of
the limiting arm probability at a strictly larger intensity. -/
theorem geometric_of_vanishing {f df : ℕ → ℝ → ℝ} {a b C : ℝ} (hab : a < b)
    (h : Bounds f df a b C) (hlim : Tendsto (fun n => f n b) atTop (𝓝 0)) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ n : ℕ, f n a ≤ q^n := by
  let t := (a+b)/2
  let s := (a+t)/2
  have ht : t ∈ Ioo a b := by dsimp [t]; constructor <;> linarith
  have hs : s ∈ Ioo a t := by dsimp [s]; constructor <;> linarith [ht.1]
  obtain ⟨A,hA,hA'⟩ := sqrt_total_of_vanishing h ⟨ht.1.le,ht.2⟩ hlim
  let D := (t-s)/(C*A)
  have hD : 0 < D := div_pos (sub_pos.mpr hs.2) (mul_pos h.c_pos hA)
  have heD : D*(C*A) = t-s := div_mul_cancel₀ _ (mul_pos h.c_pos hA).ne'
  have hpoly (n : ℕ) (hn : 0 < n) : f n s ≤ (24/D^4)*(1/(n:ℝ)^2) := by
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    let S := total (fun j => f j t) n
    have hS : 0 < S := by
      dsimp [S,total]
      have hsum := Finset.sum_nonneg (s := Finset.range n) (fun j _ => (h.unit_range (j+1) t ⟨ht.1.le,ht.2.le⟩).1)
      linarith only [hsum]
    have hrate : D*Real.sqrt n ≤ (n:ℝ)*(t-s)/(C*S) := by
      apply (le_div_iff₀ (mul_pos h.c_pos hS)).2
      calc
        _ ≤ (D*Real.sqrt n)*(C*(A*Real.sqrt n)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hA' n hn) h.c_pos.le) (by positivity)
        _ = (D*(C*A))*(Real.sqrt n)^2 := by ring
        _ = (n:ℝ)*(t-s) := by rw [heD,Real.sq_sqrt hn'.le,mul_comm]
    exact (parameter_comparison h hs.1.le hs.2.le ht.2.le n hn).trans
      ((Real.exp_le_exp.mpr (neg_le_neg hrate)).trans (exp_sqrt_le_square hD n hn))
  obtain ⟨B,hB,hB'⟩ := total_bound_of_squares (by positivity : 0 ≤ 24/D^4) hpoly
  let d := (s-a)/(C*B)
  have hd : 0 < d := div_pos (sub_pos.mpr hs.1) (mul_pos h.c_pos hB)
  refine ⟨Real.exp (-d),Real.exp_pos _,Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd),fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simpa using (h.unit_range 0 a ⟨le_rfl,hab.le⟩).2
  have hs' : s ∈ Icc a b := ⟨hs.1.le,hs.2.le.trans ht.2.le⟩
  have hS : 0 < total (fun j => f j s) n := by
    unfold total
    have hsum := Finset.sum_nonneg (s := Finset.range n) (fun j _ => (h.unit_range (j+1) s hs').1)
    linarith only [hsum]
  have hh := parameter_comparison h (s := a) (t := s) le_rfl hs.1.le hs'.2 n hn
  rw [← Real.exp_nat_mul]
  apply hh.trans (Real.exp_le_exp.mpr ?_)
  have hrate : (n:ℝ)*d ≤ (n:ℝ)*(s-a)/(C*total (fun j => f j s) n) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (sub_nonneg.mpr hs.1.le) (mul_pos h.c_pos hS)
        (mul_le_mul_of_nonneg_left (hB' n) h.c_pos.le)) (Nat.cast_nonneg n)
  linarith only [hrate]

end OMA.S_mo_128912.SharpCalculus
end

section
/-! An elementary geometric tail in the actual independent-cell Poisson process.
A simple path visiting a cell r times forces at least r marks in that cell. -/

namespace OMA.S_mo_128912.PoissonPaths

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

private instance PoissonPaths_inst_1 (lam : ℝ≥0) : IsProbabilityMeasure (cellLaw lam) := by
  unfold cellLaw
  infer_instance

/-- Dropping the first r factors of the Poisson factorial costs at most λ^r. -/
theorem poisson_tail_le (lam : ℝ≥0) (r : ℕ) :
    poissonMeasure lam (Ici r) ≤ (lam : ℝ≥0∞) ^ r := by
  have sets : Ici r = ⋃ j : ℕ, ({j + r} : Set ℕ) := by
    ext k
    simp only [mem_Ici, mem_iUnion, mem_singleton_iff]
    constructor
    · exact fun hk => ⟨k-r, by omega⟩
    · rintro ⟨j, rfl⟩
      omega
  have allNat : (⋃ j : ℕ, ({j} : Set ℕ)) = Set.univ := by ext k; simp
  have mass : (∑' j : ℕ, poissonMeasure lam {j}) = 1 := by
    calc
      _ = poissonMeasure lam (⋃ j : ℕ, ({j} : Set ℕ)) :=
        (measure_iUnion (fun i j h => Set.disjoint_singleton.mpr h) (fun j => measurableSet_singleton j)).symm
      _ = 1 := by rw [allNat, measure_univ]
  calc
    poissonMeasure lam (Ici r) ≤ ∑' j : ℕ, poissonMeasure lam {j + r} := by
      rw [sets]
      apply measure_iUnion_le
    _ ≤ ∑' j : ℕ, (lam : ℝ≥0∞)^r * poissonMeasure lam {j} := by
      apply ENNReal.tsum_le_tsum
      intro j
      rw [poissonMeasure_singleton, poissonMeasure_singleton,
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [pow_add]
      have fac : (j.factorial : ℝ) ≤ ((j + r).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (Nat.le_add_right _ _)
      calc
        _ ≤ Real.exp (-(lam : ℝ)) * ((lam : ℝ)^j * (lam : ℝ)^r) / j.factorial := by
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) fac
        _ = _ := by ring
    _ = _ := by rw [ENNReal.tsum_mul_left, mass, mul_one]

/-- Demands the available number of Poisson marks on each visited unit cell. -/
def demand {n : ℕ} (c : Fin n → Cell) : Set Sample :=
  ((Finset.univ.image c : Finset Cell) : Set Cell).pi (fun z =>
    {u : CellSample | (Finset.univ.filter fun i => c i = z).card ≤ u.1})

theorem cellLaw_count (lam : ℝ≥0) (k : ℕ) :
    cellLaw lam {u : CellSample | k ≤ u.1} = poissonMeasure lam (Ici k) := by
  change cellLaw lam (Prod.fst ⁻¹' (Ici k)) = _
  rw [← Set.prod_univ, cellLaw, Measure.prod_prod, measure_univ, mul_one]

/-- Exact void probability on any finite collection of the original unit cells. -/
theorem empty_cells_probability (lam : ℝ≥0) (F : Finset Cell) :
    processLaw lam {ω | ∀ z ∈ F, (ω z).1 = 0} =
      (ENNReal.ofReal (Real.exp (-(lam : ℝ))))^F.card := by
  let U : Set CellSample := Prod.fst ⁻¹' ({0} : Set ℕ)
  have hU : MeasurableSet U := measurable_fst (measurableSet_singleton _)
  have hval : cellLaw lam U = ENNReal.ofReal (Real.exp (-(lam : ℝ))) := by
    dsimp only [U]
    rw [← Set.prod_univ, cellLaw, Measure.prod_prod, measure_univ, mul_one, poissonMeasure_singleton]
    simp
  change (Measure.infinitePi (fun _ : Cell => cellLaw lam)) ((F : Set Cell).pi (fun _ => U)) = _
  rw [Measure.infinitePi_pi (fun _ : Cell => cellLaw lam) (s := F) (t := fun _ => U) (fun _ _ => hU)]
  simp [hval]

/-- Every prescribed itinerary of n marks has probability at most λ^n, including
itineraries returning to previously visited cells. -/
theorem measure_demand_le (lam : ℝ≥0) {n : ℕ} (c : Fin n → Cell) :
    processLaw lam (demand c) ≤ (lam : ℝ≥0∞)^n := by
  classical
  let S := Finset.univ.image c
  let count := fun z => (Finset.univ.filter fun i => c i = z).card
  have total : ∑ z ∈ S, count z = n := by
    simpa [S, count] using
      (Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin n)))
        (t := S) (g := c) (fun i _ => Finset.mem_image_of_mem c (Finset.mem_univ i))
        (fun _ => (1 : ℕ)))
  let U := fun z => {u : CellSample | count z ≤ u.1}
  have hU (z : Cell) : MeasurableSet (U z) :=
    measurable_fst (measurableSet_Ici (a := count z))
  change (Measure.infinitePi (fun _ : Cell => cellLaw lam)) ((S : Set Cell).pi U) ≤ _
  rw [Measure.infinitePi_pi (fun _ : Cell => cellLaw lam) (s := S) (t := U) (fun z _ => hU z)]
  calc
    _ ≤ ∏ z ∈ S, (lam : ℝ≥0∞)^(count z) := by
      apply Finset.prod_le_prod'
      intro z _
      change cellLaw lam {u : CellSample | count z ≤ u.1} ≤ _
      rw [cellLaw_count]
      exact poisson_tail_le _ _
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum, total]

/-- At most nine cells can follow a unit-distance edge (the present cell is included). -/
noncomputable def steps (z : Cell) : Finset Cell :=
  (Finset.Icc (z.1-1) (z.1+1)) ×ˢ (Finset.Icc (z.2-1) (z.2+1))

@[simp] theorem card_steps (z : Cell) : (steps z).card = 9 := by
  simp only [steps, Finset.card_product, Int.card_Icc]
  have h (a : ℤ) : a + 1 + 1 - (a - 1) = 3 := by ring
  rw [h, h]
  decide

private def prependCell {n : ℕ} (a : Cell) (c : Fin n → Cell) : Fin (n+1) → Cell := Fin.cons a c

/-- All length-n cell itineraries beginning immediately after a vertex of cell z. -/
noncomputable def traceFamily : (n : ℕ) → Cell → Finset (Fin n → Cell)
  | 0, _ => {fun i => Fin.elim0 i}
  | n+1, z => (steps z).biUnion (fun a => (traceFamily n a).image (prependCell a))

noncomputable abbrev traces (z : Cell) (n : ℕ) := traceFamily n z

theorem card_traces_le (z : Cell) (n : ℕ) : (traces z n).card ≤ 9^n := by
  induction n generalizing z with
  | zero => simp [traces, traceFamily]
  | succ n ih =>
    calc
      (traces z (n+1)).card ≤ ∑ a ∈ steps z, ((traces a n).image (prependCell a)).card := by
        exact (Finset.card_biUnion_le (s := steps z)
          (t := fun a => (traces a n).image (prependCell a)))
      _ ≤ ∑ _a ∈ steps z, 9 ^ n :=
        Finset.sum_le_sum (fun _ _ => Finset.card_image_le.trans (ih _))
      _ = _ := by simp [pow_succ, Nat.mul_comm]

theorem mem_traces_of_steps {n : ℕ} (c : Fin (n+1) → Cell)
    (hc : ∀ i : Fin n, c i.succ ∈ steps (c i.castSucc)) :
    Fin.tail c ∈ traces (c 0) n := by
  induction n with
  | zero =>
    simp only [traces, traceFamily, Finset.mem_singleton]
    exact Subsingleton.elim _ _
  | succ n ih =>
    simp only [traces, traceFamily, Finset.mem_biUnion, Finset.mem_image]
    refine ⟨c 1, hc 0, Fin.tail (Fin.tail c), ih (Fin.tail c) (fun i => hc i.succ), ?_⟩
    exact Fin.cons_self_tail (Fin.tail c)

/-- Closed unit squares suffice, since the graph edge cutoff is strict. -/
def InCell (x : Plane) (z : Cell) : Prop :=
  (z.1 : ℝ) ≤ x 0 ∧ x 0 ≤ (z.1 : ℝ) + 1 ∧
  (z.2 : ℝ) ≤ x 1 ∧ x 1 ≤ (z.2 : ℝ) + 1

theorem position_inCell (z : Cell) (u : Mark) : InCell (position z u) z := by
  change ((z.1 : ℝ) ≤ z.1 + (u.1 : ℝ)) ∧
    (z.1 + (u.1 : ℝ) ≤ z.1 + 1) ∧ ((z.2 : ℝ) ≤ z.2 + (u.2 : ℝ)) ∧
    (z.2 + (u.2 : ℝ) ≤ z.2 + 1)
  exact ⟨le_add_of_nonneg_right u.1.2.1, add_le_add_right u.1.2.2 _,
    le_add_of_nonneg_right u.2.2.1, add_le_add_right u.2.2.2 _⟩

private theorem coord_step {a b : ℤ} {x y : ℝ} (hx : (a : ℝ) ≤ x)
    (hx' : x ≤ (a : ℝ) + 1) (hy : (b : ℝ) ≤ y) (hy' : y ≤ (b : ℝ) + 1)
    (hd : |x-y| < 1) : a-1 ≤ b ∧ b ≤ a+1 := by
  rcases abs_lt.mp hd with ⟨hl, hu⟩
  have h1 : (a : ℝ) - 2 < b := by linarith
  have h2 : (b : ℝ) < a + 2 := by linarith
  have h3 : a - 2 < b := by exact_mod_cast h1
  have h4 : b < a + 2 := by exact_mod_cast h2
  omega

theorem cell_step_of_dist {x y : Plane} {a b : Cell} (hx : InCell x a)
    (hy : InCell y b) (hd : dist x y < 1) : b ∈ steps a := by
  have h (i : Fin 2) : |x i - y i| < 1 := by
    rw [← Real.dist_eq]
    exact (PiLp.dist_apply_le x y i).trans_lt hd
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (coord_step hx.1 hx.2.1 hy.1 hy.2.1 (h 0)),
    Finset.mem_Icc.mpr (coord_step hx.2.2.1 hx.2.2.2 hy.2.2.1 hy.2.2.2 (h 1))⟩

/-- A path of distinct points supplies distinct mark indices for every repeated cell. -/
theorem trace_of_points {n : ℕ} (ω : Sample) (v : Fin (n+1) → Plane)
    (hzero : v 0 = 0) (hinj : Function.Injective v)
    (hs : ∀ i : Fin n, v i.succ ∈ sites ω)
    (hd : ∀ i : Fin n, dist (v i.castSucc) (v i.succ) < 1) :
    ∃ c ∈ traces (0,0) n, ω ∈ demand c := by
  classical
  choose c j hj hp using hs
  let C : Fin (n+1) → Cell := Fin.cons (0,0) c
  have hc (i : Fin (n+1)) : InCell (v i) (C i) := by
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [hzero, C, InCell]
    · rw [hp k]
      simpa [C] using position_inCell (c k) ((ω (c k)).2 (j k))
  refine ⟨c, ?_, ?_⟩
  · simpa [C] using mem_traces_of_steps C (fun i => cell_step_of_dist (hc _) (hc _) (hd i))
  · intro z _
    change (Finset.univ.filter fun i => c i = z).card ≤ (ω z).1
    rw [← Finset.card_range ((ω z).1)]
    apply Finset.card_le_card_of_injOn j
    · intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      apply Finset.mem_range.mpr
      simpa [hi'] using hj i
    · intro i hi k hk hij
      have hi' := (Finset.mem_filter.mp hi).2
      have hk' := (Finset.mem_filter.mp hk).2
      apply Fin.succ_injective
      apply hinj
      rw [hp i, hp k, hi', hk', hij]

/-- The unconditioned event allows every possible endpoint, not only a Delaunay selection. -/
def longHop (n : ℕ) : Set Sample := {ω | ∃ y, n ≤ (hops (sites ω) y).toNat}

theorem longHop_subset_cylinders (n : ℕ) (hn : 0 < n) :
    longHop n ⊆ ⋃ c ∈ traces (0,0) n, demand c := by
  rintro ω ⟨y, hy⟩
  have hv : y ∈ vertices (sites ω) := by
    by_contra h
    simp [hops, h] at hy
    omega
  let a : vertices (sites ω) := ⟨0, Set.mem_insert _ _⟩
  let b : vertices (sites ω) := ⟨y, hv⟩
  have hd : n ≤ (gilbert (sites ω)).dist a b := by
    simpa [SimpleGraph.dist, hops, a, b, hv] using hy
  obtain ⟨p, hp, hlen⟩ := (SimpleGraph.Reachable.of_dist_ne_zero (by omega :
    (gilbert (sites ω)).dist a b ≠ 0)).exists_path_of_dist
  have hnlen : n ≤ p.length := hlen ▸ hd
  let v : Fin (n+1) → Plane := fun i => (p.getVert i.val).val
  have hzero : v 0 = 0 := by simp [v, a]
  have hi : Function.Injective v := by
    intro i j h
    apply Fin.ext
    apply hp.getVert_injOn (show (i : ℕ) ≤ p.length by omega)
      (show (j : ℕ) ≤ p.length by omega)
    exact Subtype.ext h
  have hsites (i : Fin n) : v i.succ ∈ sites ω := by
    have hv' : v i.succ ∈ vertices (sites ω) := (p.getVert i.succ.val).property
    rcases Set.mem_insert_iff.mp hv' with h|h
    · have he : i.succ = 0 := hi (h.trans hzero.symm)
      exact (Fin.succ_ne_zero _ he).elim
    · exact h
  have hstep (i : Fin n) : dist (v i.castSucc) (v i.succ) < 1 :=
    (p.adj_getVert_succ (show i.val < p.length by omega)).2
  obtain ⟨c, hmem, hc⟩ := trace_of_points ω v hzero hi hsites hstep
  exact Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨hmem, hc⟩⟩

/-- Exponential upper tail for the maximum finite hop distance in the origin cluster.
For λ < 1/9 this decays geometrically with n. -/
theorem measure_longHop_le (lam : ℝ≥0) (n : ℕ) :
    processLaw lam (longHop n) ≤ (9 * (lam : ℝ≥0∞))^n := by
  classical
  rcases n.eq_zero_or_pos with rfl|hn
  · simpa using (prob_le_one (μ := processLaw lam) (s := longHop 0))
  let T := traces (0,0) n
  calc
    _ ≤ processLaw lam (⋃ c ∈ T, demand c) := measure_mono (longHop_subset_cylinders n hn)
    _ ≤ ∑ c ∈ T, processLaw lam (demand c) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _c ∈ T, (lam : ℝ≥0∞)^n := Finset.sum_le_sum (fun c _ => measure_demand_le lam c)
    _ = (T.card : ℝ≥0∞) * (lam : ℝ≥0∞)^n := by simp
    _ ≤ (9 : ℝ≥0∞)^n * (lam : ℝ≥0∞)^n := by
      gcongr
      exact_mod_cast card_traces_le (0,0) n
    _ = _ := (mul_pow _ _ _).symm

theorem measure_chosen_hops_le (lam : ℝ≥0) (Y : Sample → Plane) (n : ℕ) :
    processLaw lam {ω | n ≤ (hops (sites ω) (Y ω)).toNat} ≤ (9 * (lam : ℝ≥0∞))^n :=
  (measure_mono (fun ω (h : n ≤ (hops (sites ω) (Y ω)).toNat) =>
    (show ω ∈ longHop n from ⟨Y ω, h⟩))).trans (measure_longHop_le lam n)

end OMA.S_mo_128912.PoissonPaths
end

section
/-! First-order insertion identities for the genuine independent marked Poisson cells. -/
namespace OMA.S_mo_128912.Mecke

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

noncomputable abbrev markLaw : Measure Mark := (volume : Measure unitInterval).prod volume
noncomputable abbrev sequenceLaw : Measure (ℕ → Mark) := Measure.infinitePi (fun _ : ℕ => markLaw)

private instance CellMecke_inst_1 (lam : ℝ≥0) : IsProbabilityMeasure (cellLaw lam) := by
  unfold cellLaw
  infer_instance

/-- Replacing one coordinate in a product with an independent copy preserves the joint
law, even for observables depending on infinitely many of the other coordinates. -/
theorem resample_preserving {ι α : Type*} [DecidableEq ι] [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (i : ι) :
    MeasurePreserving (fun p : (ι → α) × α => Function.update p.1 i p.2)
      ((Measure.infinitePi (fun _ : ι => μ)).prod μ)
      (Measure.infinitePi (fun _ : ι => μ)) := by
  have hm : Measurable (fun p : (ι → α) × α => Function.update p.1 i p.2) :=
    measurable_update'
  refine ⟨hm, Measure.eq_infinitePi _ (fun S T hT => ?_)⟩
  rw [Measure.map_apply hm (.pi S.countable_toSet (fun k _ => hT k))]
  let U := (↑(S.erase i) : Set ι).pi T
  let V := if i ∈ S then T i else Set.univ
  have hbox : (fun p : (ι → α) × α => Function.update p.1 i p.2) ⁻¹' ((S : Set ι).pi T)
      = U ×ˢ V := by
    ext p
    change (∀ j ∈ S, Function.update p.1 i p.2 j ∈ T j) ↔
      (∀ j ∈ S.erase i, p.1 j ∈ T j) ∧ p.2 ∈ V
    constructor
    · intro h
      refine ⟨fun j hj => ?_, ?_⟩
      · simpa only [Function.update_of_ne (Finset.mem_erase.mp hj).1] using h j (Finset.mem_erase.mp hj).2
      · by_cases hi : i ∈ S
        · simpa [V, hi] using h i hi
        · simp [V, hi]
    · rintro ⟨hr, hi⟩ j hj
      by_cases he : j = i
      · subst j
        simpa [V, hj] using hi
      · rw [Function.update_of_ne he]
        exact hr j (Finset.mem_erase.mpr ⟨he, hj⟩)
  rw [hbox, Measure.prod_prod, show Measure.infinitePi (fun _ : ι => μ) U =
    ∏ j ∈ S.erase i, μ (T j) from Measure.infinitePi_pi _ (fun j hj =>
      hT j)]
  by_cases hi : i ∈ S
  · simpa [V, hi, mul_comm] using (Finset.mul_prod_erase S (fun j => μ (T j)) hi)
  · simp [V, hi]

/-- IID mark sequences are invariant under exchanging two specified indices. -/
theorem swap_marks_preserving (j n : ℕ) :
    MeasurePreserving (fun m : ℕ → Mark => fun k => m (Equiv.swap j n k)) sequenceLaw sequenceLaw := by
  let e := Equiv.swap j n
  have he := Measure.infinitePi_map_piCongrLeft (fun _ : ℕ => markLaw) e
  refine ⟨by fun_prop, ?_⟩
  convert! he using 2
  funext m k
  simpa [e] using (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ℕ => Mark)
    e m (e k)).symm

/-- Set of points if the given cell is supplied separately from its environment. -/
abbrev configuration (ω : Sample) (z : Cell) (n : ℕ) (m : ℕ → Mark) : Set Plane :=
  sites (Function.update ω z (n,m))

theorem mem_configuration (ω : Sample) (z : Cell) (n : ℕ) (m : ℕ → Mark) (x : Plane) :
    x ∈ configuration ω z n m ↔
      (∃ j < n, x = position z (m j)) ∨
      ∃ a ≠ z, ∃ j < (ω a).1, x = position a ((ω a).2 j) := by
  constructor
  · rintro ⟨a,j,hj,hx⟩
    by_cases ha : a = z
    · subst a
      exact Or.inl ⟨j, by simpa using hj, by simpa using hx⟩
    · exact Or.inr ⟨a,ha,j, by simpa [Function.update_of_ne ha] using hj,
        by simpa [Function.update_of_ne ha] using hx⟩
  · rintro (⟨j,hj,hx⟩|⟨a,ha,j,hj,hx⟩)
    · exact ⟨z,j, by simpa using hj, by simpa using hx⟩
    · exact ⟨a,j, by simpa [Function.update_of_ne ha] using hj,
        by simpa [Function.update_of_ne ha] using hx⟩

theorem configuration_swap (ω : Sample) (z : Cell) (n j : ℕ) (hj : j ≤ n) (m : ℕ → Mark) :
    configuration ω z (n+1) (fun k => m (Equiv.swap j n k)) =
      configuration ω z (n+1) m := by
  have hbound (k : ℕ) (hk : k < n+1) : Equiv.swap j n k < n+1 := by
    by_cases h1 : k = j
    · subst k; simp
    by_cases h2 : k = n
    · subst k; simpa using Nat.lt_succ_of_le hj
    simpa [Equiv.swap_apply_of_ne_of_ne h1 h2] using hk
  ext x
  rw [mem_configuration, mem_configuration]
  apply or_congr_left
  constructor
  · rintro ⟨k, hk, hx⟩
    exact ⟨_, hbound k hk, hx⟩
  · rintro ⟨k, hk, hx⟩
    exact ⟨_, hbound k hk, by simpa using hx⟩

theorem configuration_insert (ω : Sample) (z : Cell) (n : ℕ) (m : ℕ → Mark) (u : Mark) :
    configuration ω z (n+1) (Function.update m n u) =
      insert (position z u) (configuration ω z n m) := by
  ext x
  rw [Set.mem_insert_iff, mem_configuration, mem_configuration]
  constructor
  · rintro (⟨k,hk,hx⟩|hr)
    · by_cases he : k = n
      · subst k
        exact Or.inl (by simpa using hx)
      · exact Or.inr (Or.inl ⟨k, by omega, by simpa [Function.update_of_ne he] using hx⟩)
    · exact Or.inr (Or.inr hr)
  · rintro (h|⟨k,hk,hx⟩|hr)
    · exact Or.inl ⟨n,by omega,by simpa using h⟩
    · exact Or.inl ⟨k,by omega,by simpa [Function.update_of_ne (Nat.ne_of_lt hk)] using hx⟩
    · exact Or.inr hr

/-- The elementary Poisson size-bias identity in the measure used by the problem. -/
theorem poisson_size_bias (lam : ℝ≥0) (n : ℕ) :
    (((n+1 : ℕ) : ℝ≥0∞) * poissonMeasure lam {n+1}) =
      (lam : ℝ≥0∞) * poissonMeasure lam {n} := by
  rw [poissonMeasure_singleton, poissonMeasure_singleton,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
  rw [← ENNReal.ofReal_natCast (n+1),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

private theorem measurable_fixed (z : Cell) (ω : Sample) (n j : ℕ)
    (F : Mark → Set Plane → ℝ≥0∞)
    (hF : Measurable (fun q : Mark × Sample => F q.1 (sites q.2))) :
    Measurable (fun m : ℕ → Mark => F (m j) (configuration ω z n m)) :=
  hF.comp (show Measurable (fun m : ℕ → Mark => (m j, Function.update ω z (n,m))) by fun_prop)

private theorem measurable_insert_fixed (z : Cell) (ω : Sample) (n : ℕ)
    (F : Mark → Set Plane → ℝ≥0∞)
    (hF : Measurable (fun q : Mark × Sample => F q.1 (sites q.2))) :
    Measurable (fun p : (ℕ → Mark) × Mark =>
      F p.2 (insert (position z p.2) (configuration ω z n p.1))) := by
  have hm := hF.comp (show Measurable (fun p : (ℕ → Mark) × Mark =>
    (p.2, Function.update ω z (n+1, Function.update p.1 n p.2))) by fun_prop)
  change Measurable (fun p : (ℕ → Mark) × Mark => F p.2 (configuration ω z (n+1) (Function.update p.1 n p.2))) at hm
  simpa only [configuration_insert] using hm

/-- Pointed expectation at exactly n+1 points, with all cells outside z arbitrary. -/
theorem fixed_count_insertion (z : Cell) (ω : Sample) (n : ℕ)
    (F : Mark → Set Plane → ℝ≥0∞)
    (hF : Measurable (fun q : Mark × Sample => F q.1 (sites q.2))) :
    (∫⁻ m, ∑ j ∈ Finset.range (n+1), F (m j) (configuration ω z (n+1) m) ∂sequenceLaw)
    = ((n+1 : ℕ) : ℝ≥0∞) * ∫⁻ m, ∫⁻ u, F u (insert (position z u) (configuration ω z n m))
      ∂markLaw ∂sequenceLaw := by
  let f := fun j (m : ℕ → Mark) => F (m j) (configuration ω z (n+1) m)
  have hm (j) : Measurable (f j) := measurable_fixed z ω _ j F hF
  have hswap (j) (hj : j ≤ n) :
      (∫⁻ m, f j m ∂sequenceLaw) = ∫⁻ m, f n m ∂sequenceLaw := by
    rw [← (swap_marks_preserving j n).lintegral_comp (hm j)]
    apply lintegral_congr
    intro m
    simp [f, configuration_swap ω z n j hj]
  have hlast : (∫⁻ m, f n m ∂sequenceLaw) = ∫⁻ m, ∫⁻ u,
      F u (insert (position z u) (configuration ω z n m)) ∂markLaw ∂sequenceLaw := by
    rw [← (resample_preserving markLaw n).lintegral_comp (hm n),
      lintegral_prod (fun p : (ℕ → Mark) × Mark => f n (Function.update p.1 n p.2))
        ((hm n).comp (measurable_update' (a := n))).aemeasurable]
    apply lintegral_congr
    intro m
    apply lintegral_congr
    intro u
    simp [f, configuration_insert]
  change (∫⁻ m, ∑ j ∈ Finset.range (n+1), f j m ∂sequenceLaw) = _
  rw [lintegral_finsetSum _ (fun j _ => hm j)]
  calc
    _ = ∑ _j ∈ Finset.range (n+1), ∫⁻ m, f n m ∂sequenceLaw :=
      Finset.sum_congr rfl (fun j hj => hswap j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    _ = _ := by simp [hlast]

/-- A single Poisson cell in a fixed, unrestricted outside configuration. -/
theorem fixed_environment_insertion (lam : ℝ≥0) (z : Cell) (ω : Sample)
    (F : Mark → Set Plane → ℝ≥0∞)
    (hF : Measurable (fun q : Mark × Sample => F q.1 (sites q.2))) :
    (∫⁻ q : CellSample, ∑ j ∈ Finset.range q.1, F (q.2 j) (configuration ω z q.1 q.2) ∂cellLaw lam)
    = (lam : ℝ≥0∞) * ∫⁻ q : CellSample, ∫⁻ u, F u (insert (position z u) (configuration ω z q.1 q.2))
      ∂markLaw ∂cellLaw lam := by
  let A := fun q : CellSample => ∑ j ∈ Finset.range q.1, F (q.2 j) (configuration ω z q.1 q.2)
  let B := fun q : CellSample => ∫⁻ u, F u (insert (position z u) (configuration ω z q.1 q.2)) ∂markLaw
  have hA : Measurable A := measurable_from_prod_countable_right (fun n =>
    Finset.measurable_fun_sum (Finset.range n) (fun j _ => measurable_fixed z ω n j F hF))
  have hB : Measurable B := measurable_from_prod_countable_right
    (fun n => (measurable_insert_fixed z ω n F hF).lintegral_prod_right')
  change (∫⁻ q, A q ∂(poissonMeasure lam).prod sequenceLaw) =
    (lam : ℝ≥0∞) * ∫⁻ q, B q ∂(poissonMeasure lam).prod sequenceLaw
  rw [lintegral_prod _ hA.aemeasurable, lintegral_prod _ hB.aemeasurable,
    lintegral_countable', lintegral_countable']
  let a := fun n : ℕ => (∫⁻ m, A (n,m) ∂sequenceLaw) * poissonMeasure lam {n}
  let b := fun n : ℕ => (∫⁻ m, B (n,m) ∂sequenceLaw) * poissonMeasure lam {n}
  change ∑' n, a n = (lam : ℝ≥0∞) * ∑' n, b n
  calc
    _ = ∑' n, a (n+1) := by
      calc
        _ = a 0 + ∑' n, a (n+1) := tsum_eq_zero_add' ENNReal.summable
        _ = _ := by simp [a, A]
    _ = ∑' n, (lam : ℝ≥0∞) * b n := by
      apply tsum_congr
      intro n
      dsimp only [a, b, A, B]
      rw [fixed_count_insertion z ω n F hF]
      calc
        _ = ((((n+1 : ℕ) : ℝ≥0∞) * poissonMeasure lam {n+1}) *
          ∫⁻ m, ∫⁻ u, F u (insert (position z u) (configuration ω z n m)) ∂markLaw ∂sequenceLaw) := by ac_rfl
        _ = _ := by rw [poisson_size_bias]; ac_rfl
    _ = _ := ENNReal.tsum_mul_left

end OMA.S_mo_128912.Mecke
end

section
/-! The first-order Mecke formula for finite windows of the original process.
The test function can inspect the whole configuration. -/
namespace OMA.S_mo_128912.Mecke

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

private instance WindowMecke_inst_1 (lam : ℝ≥0) : IsProbabilityMeasure (cellLaw lam) := by
  unfold cellLaw
  infer_instance

/-- Add an independent mark as the next retained mark in its own unit cell. -/
def addSample (z : Cell) (ω : Sample) (u : Mark) : Sample :=
  Function.update ω z ((ω z).1 + 1, Function.update (ω z).2 (ω z).1 u)

theorem measurable_addSample (z : Cell) :
    Measurable (fun p : Sample × Mark => addSample z p.1 p.2) := by
  let g := fun q : ℕ × (Sample × Mark) =>
    Function.update q.2.1 z (q.1+1, Function.update (q.2.1 z).2 q.1 q.2.2)
  have hm : Measurable g := by
    apply measurable_from_prod_countable_right
    intro n
    dsimp [g]
    fun_prop
  exact hm.comp (show Measurable (fun p : Sample × Mark => ((p.1 z).1,p)) by fun_prop)

@[simp] theorem sites_addSample (z : Cell) (ω : Sample) (u : Mark) :
    sites (addSample z ω u) = insert (position z u) (sites ω) := by
  simpa [configuration, addSample, Function.update_eq_self] using
    (configuration_insert ω z (ω z).1 (ω z).2 u)

noncomputable def cellSum (z : Cell) (F : Mark → Set Plane → ℝ≥0∞) (ω : Sample) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range (ω z).1, F ((ω z).2 j) (sites ω)

theorem measurable_cellSum (z : Cell) (F : Mark → Set Plane → ℝ≥0∞)
    (hF : Measurable (fun p : Mark × Sample => F p.1 (sites p.2))) :
    Measurable (cellSum z F) := by
  let g := fun q : ℕ × Sample => ∑ j ∈ Finset.range q.1, F ((q.2 z).2 j) (sites q.2)
  have hg : Measurable g := by
    apply measurable_from_prod_countable_right
    intro n
    exact Finset.measurable_fun_sum (Finset.range n) (fun j _ => hF.comp
      (show Measurable (fun ω : Sample => ((ω z).2 j, ω)) by fun_prop))
  exact hg.comp (show Measurable (fun ω : Sample => ((ω z).1,ω)) by fun_prop)

theorem measurable_palm (z : Cell) (F : Mark → Set Plane → ℝ≥0∞)
    (hF : Measurable (fun p : Mark × Sample => F p.1 (sites p.2))) :
    Measurable (fun p : Sample × Mark => F p.2 (insert (position z p.2) (sites p.1))) := by
  have h := hF.comp (measurable_snd.prodMk (measurable_addSample z))
  simpa only [Function.comp_def, sites_addSample] using h

/-- Mecke insertion in one specified cell of the infinite planar sample. -/
theorem cell_mecke (lam : ℝ≥0) (z : Cell) (F : Mark → Set Plane → ℝ≥0∞)
    (hF : Measurable (fun p : Mark × Sample => F p.1 (sites p.2))) :
    (∫⁻ ω, cellSum z F ω ∂processLaw lam) =
      (lam : ℝ≥0∞) * ∫⁻ u, ∫⁻ ω, F u (insert (position z u) (sites ω)) ∂processLaw lam ∂markLaw := by
  let R := fun ω : Sample => ∫⁻ u, F u (insert (position z u) (sites ω)) ∂markLaw
  have hp := measurable_palm z F hF
  have hR : Measurable R := hp.lintegral_prod_right'
  have resample (g : Sample → ℝ≥0∞) (hg : Measurable g) :
      (∫⁻ ω, g ω ∂processLaw lam) =
        ∫⁻ ω, ∫⁻ q, g (Function.update ω z q) ∂cellLaw lam ∂processLaw lam := by
    calc
      _ = ∫⁻ p : Sample × CellSample, g (Function.update p.1 z p.2)
          ∂(processLaw lam).prod (cellLaw lam) :=
        ((resample_preserving (cellLaw lam) z).lintegral_comp hg).symm
      _ = _ := lintegral_prod _ (hg.comp (measurable_update' (a := z))).aemeasurable
  have hfix (ω : Sample) :
      (∫⁻ q, cellSum z F (Function.update ω z q) ∂cellLaw lam) =
        (lam : ℝ≥0∞) * ∫⁻ q, R (Function.update ω z q) ∂cellLaw lam := by
    simpa [cellSum, R, configuration] using fixed_environment_insertion lam z ω F hF
  calc
    _ = ∫⁻ ω, ∫⁻ q, cellSum z F (Function.update ω z q) ∂cellLaw lam ∂processLaw lam :=
      resample _ (measurable_cellSum z F hF)
    _ = ∫⁻ ω, (lam : ℝ≥0∞) * ∫⁻ q, R (Function.update ω z q) ∂cellLaw lam ∂processLaw lam :=
      lintegral_congr hfix
    _ = (lam : ℝ≥0∞) * ∫⁻ ω, R ω ∂processLaw lam := by
      rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, ← resample _ hR]
    _ = _ := congrArg ((lam : ℝ≥0∞) * ·) (lintegral_lintegral_swap hp.aemeasurable)

/-- Finite unions of cells, with a genuinely configuration-dependent global test.
The left side counts marks and the right side integrates the location of an inserted point. -/
theorem finite_window_mecke (lam : ℝ≥0) (S : Finset Cell) (F : Plane → Set Plane → ℝ≥0∞)
    (hF : ∀ z ∈ S, Measurable (fun p : Mark × Sample => F (position z p.1) (sites p.2))) :
    (∫⁻ ω, ∑ z ∈ S, cellSum z (fun u s => F (position z u) s) ω ∂processLaw lam) =
      (lam : ℝ≥0∞) * ∑ z ∈ S, ∫⁻ u, ∫⁻ ω,
        F (position z u) (insert (position z u) (sites ω)) ∂processLaw lam ∂markLaw := by
  rw [lintegral_finsetSum _ (fun z hz => measurable_cellSum z _ (hF z hz)), Finset.mul_sum]
  exact Finset.sum_congr rfl (fun z hz => cell_mecke lam z _ (hF z hz))

end OMA.S_mo_128912.Mecke
end

section
/-! Monotone intensity coupling of the original infinite-cell process. -/
namespace OMA.S_mo_128912.Sprinkling

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators

private instance Sprinkling_inst_1 (lam : ℝ≥0) : IsProbabilityMeasure (cellLaw lam) := by
  unfold cellLaw
  infer_instance

/-- Pairing coordinatewise two independent product sequences preserves their product law. -/
theorem zip_preserving {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasurePreserving (fun p : (ι → α) × (ι → β) => fun i => (p.1 i,p.2 i))
      ((Measure.infinitePi (fun _ : ι => μ)).prod (Measure.infinitePi (fun _ : ι => ν)))
      (Measure.infinitePi (fun _ : ι => μ.prod ν)) := by
  classical
  have hzip : Measurable (fun p : (ι → α) × (ι → β) => fun i => (p.1 i,p.2 i)) := by fun_prop
  refine ⟨hzip, Measure.eq_infinitePi _ (fun S T hT => ?_)⟩
  have hA : MeasurePreserving (S.restrict (π := fun _ : ι => α)) (Measure.infinitePi fun _ => μ)
      (Measure.pi (fun _ : S => μ)) := ⟨measurable_restrict _, Measure.infinitePi_map_restrict _⟩
  have hB : MeasurePreserving (S.restrict (π := fun _ : ι => β)) (Measure.infinitePi fun _ => ν)
      (Measure.pi (fun _ : S => ν)) := ⟨measurable_restrict _, Measure.infinitePi_map_restrict _⟩
  have hP := (measurePreserving_arrowProdEquivProdArrow α β S (fun _ => μ) (fun _ => ν)).symm.comp
    (hA.prod hB)
  let H := fun p : (ι → α) × (ι → β) => fun i : S => (p.1 i,p.2 i)
  have hp : MeasurePreserving H _ (Measure.pi (fun _ : S => μ.prod ν)) := hP
  let B := (Set.univ : Set S).pi (fun i : S => T i)
  have mB : MeasurableSet B := MeasurableSet.univ_pi (fun i => hT i)
  rw [Measure.map_apply hzip (.pi S.countable_toSet (fun i _ => hT i))]
  have he : (fun p : (ι → α) × (ι → β) => fun i => (p.1 i,p.2 i)) ⁻¹' ((S : Set ι).pi T)
      = H ⁻¹' B := by
    ext p
    change (∀ i ∈ S, (p.1 i,p.2 i) ∈ T i) ↔ ∀ i : S, i ∈ Set.univ → (p.1 i,p.2 i) ∈ T i
    simp
  rw [he, hp.measure_preimage mB.nullMeasurableSet]
  change Measure.pi _ ((Set.univ : Set S).pi _) = _
  rw [Measure.pi_pi, Finset.univ_eq_attach]
  exact Finset.prod_attach S (fun i => (μ.prod ν) (T i))

abbrev Counts := Cell → ℕ
noncomputable abbrev countLaw (t : ℝ≥0) : Measure Counts := Measure.infinitePi (fun _ : Cell => poissonMeasure t)

def raiseCell (p : CellSample × ℕ) : CellSample := (p.1.1+p.2,p.1.2)

def raise (ω : Sample) (k : Counts) : Sample := fun z => raiseCell (ω z,k z)

theorem sites_subset_raise (ω : Sample) (k : Counts) : sites ω ⊆ sites (raise ω k) := by
  rintro x ⟨z,j,hj,hpos⟩
  exact ⟨z,j,hj.trans_le (Nat.le_add_right _ _),hpos⟩

theorem raiseCell_preserving (l t : ℝ≥0) :
    MeasurePreserving raiseCell ((cellLaw l).prod (poissonMeasure t)) (cellLaw (l+t)) := by
  let P := poissonMeasure l
  let Q := poissonMeasure t
  let M := Mecke.sequenceLaw
  have hA : MeasurePreserving (fun p : ℕ × ℕ => p.1+p.2) (P.prod Q) (poissonMeasure (l+t)) :=
    ⟨by fun_prop, (poissonMeasure_conv_poissonMeasure l t)⟩
  have h1 := measurePreserving_prodAssoc P M Q
  have h2 := (MeasurePreserving.id P).prod (Measure.measurePreserving_swap (μ := M) (ν := Q))
  have h3 := (measurePreserving_prodAssoc P Q M).symm
  exact (hA.prod (MeasurePreserving.id M)).comp (h3.comp (h2.comp h1))

/-- The sample generated by independent Poisson increments has the homogeneous larger intensity. -/
theorem raise_preserving (l t : ℝ≥0) :
    MeasurePreserving (fun p : Sample × Counts => raise p.1 p.2)
      ((processLaw l).prod (countLaw t)) (processLaw (l+t)) := by
  have hzip := zip_preserving (ι := Cell) (cellLaw l) (poissonMeasure t)
  have hcell := raiseCell_preserving l t
  have hm : MeasurePreserving (fun p : Cell → CellSample × ℕ => fun z => raiseCell (p z))
      (Measure.infinitePi fun _ : Cell => (cellLaw l).prod (poissonMeasure t)) (processLaw (l+t)) := by
    refine ⟨measurable_pi_lambda _ (fun i => hcell.measurable.comp (measurable_pi_apply i)), ?_⟩
    rw [Measure.infinitePi_map_pi _ (fun _ => hcell.measurable), hcell.map_eq]
    rfl
  exact hm.comp hzip

/-- True monotonicity in the intensity for any measurable increasing configuration event. -/
theorem probability_increasing (l t : ℝ≥0) (E : Set Plane → Prop)
    (hm : MeasurableSet {ω : Sample | E (sites ω)})
    (hinc : ∀ s u : Set Plane, s ⊆ u → E s → E u) :
    processLaw l {ω | E (sites ω)} ≤ processLaw (l+t) {ω | E (sites ω)} := by
  let T := {ω : Sample | E (sites ω)}
  have hf : MeasurePreserving Prod.fst ((processLaw l).prod (countLaw t)) (processLaw l) :=
    measurePreserving_fst
  change processLaw l T ≤ processLaw (l+t) T
  rw [← hf.measure_preimage hm.nullMeasurableSet, ← (raise_preserving l t).measure_preimage hm.nullMeasurableSet]
  exact measure_mono (fun p h => hinc _ _ (sites_subset_raise p.1 p.2) h)

end OMA.S_mo_128912.Sprinkling
end

section
/-! A finite-increment form of the Poisson Russo lower bound for increasing events
of the entire infinite configuration. -/
namespace OMA.S_mo_128912.Sprinkling

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

def raiseOne (z : Cell) (ω : Sample) : Sample := Function.update ω z ((ω z).1+1,(ω z).2)

theorem measurable_raiseOne (z : Cell) : Measurable (raiseOne z) := by
  unfold raiseOne
  fun_prop

/-- The mark which is next in a cell's independent uniform list is pivotal. -/
def pivotal (E : Set Plane → Prop) (z : Cell) : Set Sample :=
  {ω | E (sites (raiseOne z ω)) ∧ ¬ E (sites ω)}

theorem measurableSet_pivotal {E : Set Plane → Prop} (hm : MeasurableSet {ω : Sample | E (sites ω)})
    (z : Cell) : MeasurableSet (pivotal E z) :=
  (hm.preimage (measurable_raiseOne z)).inter hm.compl

def isolatedIncrement (S : Finset Cell) (z : Cell) : Set Counts :=
  (S : Set Cell).pi (fun a => if a = z then {1} else {0})

theorem measurableSet_increment (S : Finset Cell) (z : Cell) :
    MeasurableSet (isolatedIncrement S z) :=
  MeasurableSet.pi S.countable_toSet (fun a _ => by by_cases h : a=z <;> simp [h])

theorem measure_increment (t : ℝ≥0) (S : Finset Cell) (z : Cell) (hz : z ∈ S) :
    countLaw t (isolatedIncrement S z) =
      ((ENNReal.ofReal (Real.exp (-(t:ℝ))))^S.card) * (t : ℝ≥0∞) := by
  classical
  let b := ENNReal.ofReal (Real.exp (-(t:ℝ)))
  have h0 : poissonMeasure t {0} = b := by simp [poissonMeasure_singleton,b]
  have h1 : poissonMeasure t {1} = b * (t : ℝ≥0∞) := by
    rw [poissonMeasure_singleton]; simp [b, ENNReal.ofReal_mul (Real.exp_pos _).le]
  unfold isolatedIncrement countLaw
  rw [Measure.infinitePi_pi _ (fun a _ => by by_cases h : a=z <;> simp [h])]
  calc
    _ = ∏ a ∈ S, b * (if a=z then (t:ℝ≥0∞) else 1) := by
      apply Finset.prod_congr rfl
      intro a _
      by_cases h : a=z <;> simp [h,h0,h1]
    _ = _ := by rw [Finset.prod_mul_distrib]; simp [hz,b]

theorem increment_disjoint {S : Finset Cell} {z w : Cell} (hz : z ∈ S) (h : z ≠ w) :
    Disjoint (isolatedIncrement S z) (isolatedIncrement S w) := by
  rw [Set.disjoint_left]
  intro k hk hk'
  have h1 : k z = 1 := by simpa using hk z hz
  have h0 : k z = 0 := by simpa [h] using hk' z hz
  omega

theorem sites_raiseOne_subset (z : Cell) (ω : Sample) (k : Counts) (hk : 1 ≤ k z) :
    sites (raiseOne z ω) ⊆ sites (raise ω k) := by
  rintro x ⟨a,j,hj,hx⟩
  by_cases h : a=z
  · subst a
    simp only [raiseOne, Function.update_self] at hj hx
    exact ⟨z,j,hj.trans_le (Nat.add_le_add_left hk _),hx⟩
  · simp only [raiseOne, Function.update_of_ne h] at hj hx
    exact ⟨a,j,hj.trans_le (Nat.le_add_right _ _),hx⟩

/-- No finitary dependence assumption on E: extra increments anywhere outside S can
only help the event. The coefficient tends to one after dividing by the intensity step. -/
theorem probability_increment_lower (l t : ℝ≥0) (S : Finset Cell) (E : Set Plane → Prop)
    (hm : MeasurableSet {ω : Sample | E (sites ω)})
    (hinc : ∀ s u : Set Plane, s ⊆ u → E s → E u) :
    processLaw l {ω | E (sites ω)} +
      ((ENNReal.ofReal (Real.exp (-(t:ℝ))))^S.card * (t : ℝ≥0∞)) *
        (∑ z ∈ S, processLaw l (pivotal E z)) ≤ processLaw (l+t) {ω | E (sites ω)} := by
  classical
  let T := {ω : Sample | E (sites ω)}
  let P := (processLaw l).prod (countLaw t)
  let B := fun z => pivotal E z ×ˢ isolatedIncrement S z
  let U := ⋃ z ∈ S, B z
  have hB z : MeasurableSet (B z) := (measurableSet_pivotal hm z).prod (measurableSet_increment _ _)
  have hUd : (S : Set Cell).PairwiseDisjoint B := by
    intro z hz w hw hzw
    exact Set.disjoint_left.mpr (fun p hp hp' => Set.disjoint_left.mp (increment_disjoint hz hzw) hp.2 hp'.2)
  have hU : P U = ∑ z ∈ S, P (B z) := measure_biUnion_finset hUd (fun z _ => hB z)
  have hTU : Disjoint (T ×ˢ (univ : Set Counts)) U := by
    apply Set.disjoint_left.mpr
    intro p hp h
    obtain ⟨z,hz,hz'⟩ := Set.mem_iUnion₂.mp h
    exact hz'.1.2 hp.1
  have hcover : (T ×ˢ (univ : Set Counts)) ∪ U ⊆
      (fun p : Sample × Counts => raise p.1 p.2) ⁻¹' T := by
    rintro p (h|h)
    · exact hinc _ _ (sites_subset_raise p.1 p.2) h.1
    · obtain ⟨z,hz,hz'⟩ := Set.mem_iUnion₂.mp h
      have h1 : p.2 z=1 := by simpa using hz'.2 z hz
      exact hinc _ _ (sites_raiseOne_subset z p.1 p.2 h1.ge) hz'.1.1
  have hmU : MeasurableSet U := MeasurableSet.biUnion S.countable_toSet (fun z _ => hB z)
  have he := (measure_mono (μ := P) hcover).trans_eq
    ((raise_preserving l t).measure_preimage hm.nullMeasurableSet)
  rw [measure_union hTU hmU, hU] at he
  change P (T ×ˢ (univ : Set Counts)) + _ ≤ _ at he
  unfold P B at he
  simp only [Measure.prod_prod, measure_univ, mul_one] at he
  change processLaw l T + _ ≤ processLaw (l+t) T
  convert he using 2
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun z hz => by rw [measure_increment t S z hz, mul_comm])

end OMA.S_mo_128912.Sprinkling
end

section
/-! Right lower Dini derivative in the common intensity of all cells. -/
namespace OMA.S_mo_128912.Sprinkling

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

theorem secant_pivotal_lower (l : ℝ≥0) (h : ℝ) (hh : 0 < h) (S : Finset Cell)
    (E : Set Plane → Prop) (hm : MeasurableSet {ω : Sample | E (sites ω)})
    (hinc : ∀ s u : Set Plane, s ⊆ u → E s → E u) :
    Real.exp (-h)^S.card * (∑ z ∈ S, (processLaw l).real (pivotal E z)) ≤
      ((processLaw (l + h.toNNReal)).real {ω | E (sites ω)} -
        (processLaw l).real {ω | E (sites ω)}) / h := by
  have he := ENNReal.toReal_mono (measure_ne_top _ _)
    (probability_increment_lower l h.toNNReal S E hm hinc)
  rw [ENNReal.toReal_add (measure_ne_top _ _) (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top) (ENNReal.sum_ne_top.mpr (fun _ _ => measure_ne_top _ _)))] at he
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.coe_toReal, Real.coe_toNNReal h hh.le, ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] at he
  apply (le_div_iff₀ hh).2
  change _ ≤ (processLaw (l+h.toNNReal) {ω | E (sites ω)}).toReal -
    (processLaw l {ω | E (sites ω)}).toReal
  change Real.exp (-h)^S.card * (∑ z ∈ S, (processLaw l (pivotal E z)).toReal) * h ≤ _
  linarith

/-- The lower right Dini derivative dominates the sum of pivotal probabilities
in every finite window, even if the increasing event depends on all cells.
The formulation by eventual one-sided lower bounds also covers infinite derivatives. -/
theorem right_dini_pivotal_lower (l : ℝ≥0) (S : Finset Cell)
    (E : Set Plane → Prop) (hm : MeasurableSet {ω : Sample | E (sites ω)})
    (hinc : ∀ s u : Set Plane, s ⊆ u → E s → E u)
    (a : ℝ) (ha : a < ∑ z ∈ S, (processLaw l).real (pivotal E z)) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, a <
      ((processLaw (l+h.toNNReal)).real {ω | E (sites ω)} -
        (processLaw l).real {ω | E (sites ω)}) / h := by
  let c := ∑ z ∈ S, (processLaw l).real (pivotal E z)
  have ht : Tendsto (fun h : ℝ => Real.exp (-h)^S.card * c) (𝓝[>] 0) (𝓝 c) := by
    have hc : Continuous (fun h : ℝ => Real.exp (-h)^S.card * c) := by fun_prop
    simpa only [neg_zero, Real.exp_zero, one_pow, one_mul] using
      ((hc.tendsto 0).mono_left nhdsWithin_le_nhds)
  filter_upwards [ht.eventually (lt_mem_nhds ha), self_mem_nhdsWithin] with h hcut hh
  exact hcut.trans_le (secant_pivotal_lower l h hh S E hm hinc)

end OMA.S_mo_128912.Sprinkling
end

section
/-! For a finite-window event the one-insertion estimate has a quadratic error.
This proves the common-intensity right derivative, using the actual coupled process. -/
namespace OMA.S_mo_128912.Sprinkling

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

def twoAt (z w : Cell) : Set Counts :=
  if z=w then {k | 2 ≤ k z} else {k | 1 ≤ k z ∧ 1 ≤ k w}

def multipleIn (S : Finset Cell) : Set Counts := ⋃ a ∈ S ×ˢ S, twoAt a.1 a.2

theorem measurableSet_twoAt (z w : Cell) : MeasurableSet (twoAt z w) := by
  by_cases h : z=w
  · rw [twoAt, if_pos h]
    exact measurableSet_le measurable_const (measurable_pi_apply z)
  · rw [twoAt, if_neg h]
    exact (measurableSet_le measurable_const (measurable_pi_apply z)).inter
      (measurableSet_le measurable_const (measurable_pi_apply w))

theorem measure_twoAt_le (t : ℝ≥0) (z w : Cell) : countLaw t (twoAt z w) ≤ (t : ℝ≥0∞)^2 := by
  by_cases h : z=w
  · have hp := measurePreserving_eval_infinitePi (fun _ : Cell => poissonMeasure t) z
    rw [twoAt,if_pos h]
    change countLaw t ((fun k : Counts => k z) ⁻¹' Ici 2) ≤ _
    rw [hp.measure_preimage measurableSet_Ici.nullMeasurableSet]
    exact PoissonPaths.poisson_tail_le t 2
  · have hp : MeasurePreserving (fun k : Counts => (k z,k w)) (countLaw t)
          ((poissonMeasure t).prod (poissonMeasure t)) :=
      ⟨by fun_prop,Measure.infinitePi_map_eval_prod h⟩
    rw [twoAt,if_neg h]
    change countLaw t ((fun k : Counts => (k z,k w)) ⁻¹' ((Ici 1) ×ˢ (Ici 1))) ≤ _
    rw [hp.measure_preimage ((measurableSet_Ici.prod measurableSet_Ici).nullMeasurableSet),
      Measure.prod_prod,pow_two]
    have hu : poissonMeasure t (Ici 1) ≤ (t : ℝ≥0∞) := by simpa using PoissonPaths.poisson_tail_le t 1
    gcongr

theorem measure_multipleIn_le (t : ℝ≥0) (S : Finset Cell) :
    countLaw t (multipleIn S) ≤ (S.card : ℝ≥0∞)^2 * (t : ℝ≥0∞)^2 := by
  calc
    _ ≤ ∑ a ∈ S ×ˢ S, countLaw t (twoAt a.1 a.2) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _a ∈ S ×ˢ S, (t : ℝ≥0∞)^2 := Finset.sum_le_sum (fun _ _ => measure_twoAt_le t _ _)
    _ = _ := by simp [pow_two, mul_assoc]

private theorem zero_or_single_of_not_multiple (S : Finset Cell) (k : Counts) (hm : k ∉ multipleIn S) :
    (∀ z ∈ S, k z = 0) ∨ ∃ z ∈ S, k ∈ isolatedIncrement S z := by
  classical
  by_cases h : ∀ z ∈ S, k z = 0
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨z,hz,hk⟩ := h
  refine ⟨z,hz,fun a ha => ?_⟩
  have hnot (u v : Cell) (hu : u ∈ S) (hv : v ∈ S) : k ∉ twoAt u v :=
    fun hv' => hm (Set.mem_iUnion₂.mpr ⟨(u,v),Finset.mem_product.mpr ⟨hu,hv⟩,hv'⟩)
  by_cases he : a=z
  · subst a
    have hl : ¬2 ≤ k z := by simpa [twoAt] using hnot z z hz hz
    simp only [if_true, mem_singleton_iff]
    omega
  · have hl := hnot a z ha hz
    simp only [twoAt, if_neg he, mem_ofPred_eq, not_and] at hl
    simp only [if_neg he, mem_singleton_iff]
    by_contra hn
    exact hl (by omega) (by omega)

theorem probability_increment_upper (l t : ℝ≥0) (S : Finset Cell) (E : Set Plane → Prop)
    (hm : MeasurableSet {ω : Sample | E (sites ω)})
    (hS : DependsOn (fun ω : Sample => E (sites ω)) (S : Set Cell)) :
    processLaw (l+t) {ω | E (sites ω)} ≤ processLaw l {ω | E (sites ω)} +
      ((ENNReal.ofReal (Real.exp (-(t:ℝ))))^S.card * (t : ℝ≥0∞)) *
        (∑ z ∈ S, processLaw l (pivotal E z)) + (S.card : ℝ≥0∞)^2 * (t : ℝ≥0∞)^2 := by
  classical
  let T := {ω : Sample | E (sites ω)}
  let P := (processLaw l).prod (countLaw t)
  let B := fun z => pivotal E z ×ˢ isolatedIncrement S z
  let U := ⋃ z ∈ S, B z
  let V := (Set.univ : Set Sample) ×ˢ multipleIn S
  have hcover : (fun p : Sample × Counts => raise p.1 p.2) ⁻¹' T ⊆
      ((T ×ˢ (univ : Set Counts)) ∪ U) ∪ V := by
    intro p h
    by_cases hv : p.2 ∈ multipleIn S
    · exact Or.inr ⟨Set.mem_univ _,hv⟩
    apply Or.inl
    by_cases ht : E (sites p.1)
    · exact Or.inl ⟨ht,Set.mem_univ _⟩
    rcases zero_or_single_of_not_multiple S p.2 hv with hzero|⟨z,hz,his⟩
    · have he : E (sites (raise p.1 p.2)) = E (sites p.1) :=
        hS (fun i hi => by simp [raise,raiseCell,hzero i hi])
      exact (ht (he ▸ h)).elim
    · have he : E (sites (raise p.1 p.2)) = E (sites (raiseOne z p.1)) := by
        apply hS
        intro i hi
        have hki := his i hi
        by_cases heq : i=z
        · subst i
          have h1 : p.2 z=1 := by simpa using hki
          simp [raise,raiseCell,raiseOne,h1]
        · have h0 : p.2 i=0 := by simpa [heq] using hki
          simp [raise,raiseCell,raiseOne,h0,Function.update_of_ne heq]
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨z,hz,⟨⟨he ▸ h,ht⟩,his⟩⟩)
  calc
    _ = P ((fun p : Sample × Counts => raise p.1 p.2) ⁻¹' T) :=
      ((raise_preserving l t).measure_preimage hm.nullMeasurableSet).symm
    _ ≤ P (((T ×ˢ (univ : Set Counts)) ∪ U) ∪ V) := measure_mono hcover
    _ ≤ (P (T ×ˢ (univ : Set Counts)) + P U) + P V :=
      (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ ≤ (P (T ×ˢ (univ : Set Counts)) + ∑ z ∈ S, P (B z)) + P V := by
      gcongr
      exact measure_biUnion_finset_le _ _
    _ ≤ _ := by
      unfold P B V
      simp only [Measure.prod_prod,measure_univ,mul_one,one_mul]
      rw [Finset.mul_sum]
      have he : (∑ z ∈ S, processLaw l (pivotal E z) * countLaw t (isolatedIncrement S z)) =
          ∑ _z ∈ S, (ENNReal.ofReal (Real.exp (-(t:ℝ))))^S.card * (t:ℝ≥0∞) *
            processLaw l (pivotal E _z) :=
        Finset.sum_congr rfl (fun z hz => by rw [measure_increment t S z hz,mul_comm])
      rw [he]
      exact add_le_add_right (measure_multipleIn_le t S) _

theorem secant_pivotal_upper (l : ℝ≥0) (h : ℝ) (hh : 0 < h) (S : Finset Cell)
    (E : Set Plane → Prop) (hm : MeasurableSet {ω : Sample | E (sites ω)})
    (hS : DependsOn (fun ω : Sample => E (sites ω)) (S : Set Cell)) :
    ((processLaw (l + h.toNNReal)).real {ω | E (sites ω)} -
        (processLaw l).real {ω | E (sites ω)}) / h ≤
      Real.exp (-h)^S.card * (∑ z ∈ S, (processLaw l).real (pivotal E z)) + (S.card : ℝ)^2*h := by
  let t := h.toNNReal
  let T : Set Sample := {ω | E (sites ω)}
  let w : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(t:ℝ)))^S.card * (t : ℝ≥0∞)
  let r : ℝ≥0∞ := (S.card : ℝ≥0∞)^2 * (t : ℝ≥0∞)^2
  let a : ℝ≥0∞ := ∑ z ∈ S, processLaw l (pivotal E z)
  have hw : w ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top
  have hr : r ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp)) (ENNReal.pow_ne_top ENNReal.coe_ne_top)
  have ha : a ≠ ⊤ := ENNReal.sum_ne_top.mpr (fun _ _ => measure_ne_top _ _)
  have hwa := ENNReal.mul_ne_top hw ha
  have hl := ENNReal.add_ne_top.mpr ⟨measure_ne_top (processLaw l) T,hwa⟩
  have hu : processLaw (l+t) T ≤ processLaw l T + w*a + r := probability_increment_upper l t S E hm hS
  have he := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hl,hr⟩) hu
  rw [ENNReal.toReal_add hl hr, ENNReal.toReal_add (measure_ne_top _ _) hwa] at he
  dsimp only [t,w,r,a] at he
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.coe_toReal, Real.coe_toNNReal h hh.le, ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _),
    ENNReal.toReal_natCast] at he
  apply (div_le_iff₀ hh).2
  change (processLaw (l + h.toNNReal) T).toReal - (processLaw l T).toReal ≤
    (Real.exp (-h)^S.card * (∑ z ∈ S, (processLaw l (pivotal E z)).toReal) + (S.card : ℝ)^2*h)*h
  linarith

/-- Differentiation from above in the shared intensity of all the cells, for every
increasing measurable event decided by a finite set of cells. -/
theorem finite_window_russo_right (l : ℝ≥0) (S : Finset Cell) (E : Set Plane → Prop)
    (hm : MeasurableSet {ω : Sample | E (sites ω)})
    (hinc : ∀ s u : Set Plane, s ⊆ u → E s → E u)
    (hS : DependsOn (fun ω : Sample => E (sites ω)) (S : Set Cell)) :
    Tendsto (fun h : ℝ => ((processLaw (l + h.toNNReal)).real {ω | E (sites ω)} -
      (processLaw l).real {ω | E (sites ω)}) / h) (𝓝[>] 0)
      (𝓝 (∑ z ∈ S, (processLaw l).real (pivotal E z))) := by
  let c := ∑ z ∈ S, (processLaw l).real (pivotal E z)
  have hc : Continuous (fun h : ℝ => Real.exp (-h)^S.card * c) := by fun_prop
  have hd : Continuous (fun h : ℝ => Real.exp (-h)^S.card * c + (S.card : ℝ)^2*h) := by fun_prop
  have h1 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have h2 := (hd.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  simp only [neg_zero,Real.exp_zero,one_pow,one_mul,mul_zero,add_zero] at h1 h2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact secant_pivotal_lower l h hh S E hm hinc
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact secant_pivotal_upper l h hh S E hm hS

end OMA.S_mo_128912.Sprinkling
end

section
namespace OMA.S_mo_128912.Geometry

open Set Metric

/-- Euclidean path length is bounded by hop count in the official Gilbert graph. -/
theorem straight_dist_le_walk_length {s : Set Plane} {u v : vertices s}
    (w : (gilbert s).Walk u v) : dist (u : Plane) (v : Plane) ≤ (w.length : ℝ) := by
  induction w with
  | nil => simp
  | @cons a b c hab p ih =>
    have hstep : dist (a : Plane) (b : Plane) < 1 := hab.2
    have htri := dist_triangle (a : Plane) (b : Plane) (c : Plane)
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- Every visited vertex is within the total hop count of the first vertex. -/
theorem dist_to_visited_le_walk_length {s : Set Plane} {u v z : vertices s}
    (w : (gilbert s).Walk u v) (hz : z ∈ w.support) :
    dist (u : Plane) (z : Plane) ≤ (w.length : ℝ) := by
  classical
  exact (straight_dist_le_walk_length (w.takeUntil z hz)).trans
    (by exact_mod_cast w.length_takeUntil_le_length hz)

/-- Connected vertices in different components of the graph induced on the closed
disk force a detour to radius strictly larger than R, even for a shortest path. -/
theorem shortest_detour_of_induced_disconnection {s : Set Plane} {u v : vertices s}
    {center : Plane} {R r : ℝ}
    (hu : dist (u : Plane) center ≤ r)
    (huR : dist (u : Plane) center ≤ R) (hvR : dist (v : Plane) center ≤ R)
    (global : (gilbert s).Reachable u v)
    (local_separation : ¬ ((gilbert s).induce
      {w : vertices s | dist (w : Plane) center ≤ R}).Reachable ⟨u, huR⟩ ⟨v, hvR⟩) :
    R - r < ((gilbert s).dist u v : ℝ) := by
  obtain ⟨w, hlen⟩ := global.exists_walk_length_eq_dist
  have hout : ∃ z ∈ w.support, R < dist (z : Plane) center := by
    by_contra! hin
    exact local_separation ⟨w.induce {q : vertices s | dist (q : Plane) center ≤ R} hin⟩
  obtain ⟨z, hz, houter⟩ := hout
  have hbound := dist_to_visited_le_walk_length w hz
  have htri := dist_triangle (z : Plane) (u : Plane) center
  rw [dist_comm (z : Plane) (u : Plane)] at htri
  rw [← hlen]
  linarith

/-- A form on the exact truncated hop variable in the problem after moving the
start point to the origin. The observation window can have arbitrary centre. -/
theorem hops_toNat_gt_of_induced_disconnection {s : Set Plane} {y center : Plane}
    {R r : ℝ} (hy : y ∈ vertices s)
    (hu : dist (0 : Plane) center ≤ r)
    (huR : dist (0 : Plane) center ≤ R) (hyR : dist y center ≤ R)
    (hconn : hops s y ≠ ⊤)
    (hlocal : ¬ ((gilbert s).induce {q : vertices s | dist (q : Plane) center ≤ R}).Reachable
      ⟨⟨0, Set.mem_insert 0 s⟩, huR⟩ ⟨⟨y, hy⟩, hyR⟩) :
    R - r < ((hops s y).toNat : ℝ) := by
  classical
  simp only [hops, dif_pos hy] at hconn ⊢
  exact shortest_detour_of_induced_disconnection hu huR hyR
    (SimpleGraph.reachable_of_edist_ne_top hconn) hlocal

end OMA.S_mo_128912.Geometry
end

section
/-! The lower bound on the critical intensity follows from the actual process
and its geometric hop tail, for every sample of locally finite marks. -/

namespace OMA.S_mo_128912.PoissonPaths

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-- A finite Euclidean window meets finitely many of the augmented sites for
every sample, including samples having repeated positions on cell boundaries. -/
theorem finite_window (ω : Sample) (N : ℕ) :
    {x : Plane | x ∈ vertices (sites ω) ∧ dist 0 x ≤ (N : ℝ)}.Finite := by
  classical
  let I := Finset.Icc (-(N : ℤ) - 1) (N : ℤ)
  let Z : Finset Cell := I ×ˢ I
  let V := Z.biUnion fun z => (Finset.range (ω z).1).image
    (fun j => position z ((ω z).2 j))
  apply (V.finite_toSet.insert 0).subset
  rintro x ⟨hx, hd⟩
  rcases Set.mem_insert_iff.mp hx with rfl|h
  · exact Set.mem_insert _ _
  · obtain ⟨z, j, hj, rfl⟩ := h
    let y := position z ((ω z).2 j)
    have hwithin : InCell y z := position_inCell z _
    have hc (i : Fin 2) : |y i| ≤ (N : ℝ) := by
      have h0 := (PiLp.dist_apply_le (0 : Plane) y i).trans hd
      simpa [Real.dist_eq] using h0
    have memI {k : ℤ} {x : ℝ} (h1 : (k : ℝ) ≤ x) (h2 : x ≤ k + 1)
        (h3 : |x| ≤ (N : ℝ)) : k ∈ I := by
      obtain ⟨hl,hu⟩ := abs_le.mp h3
      have hlo : -(N : ℝ) - 1 ≤ k := by linarith
      have hhi : (k : ℝ) ≤ N := by linarith
      apply Finset.mem_Icc.mpr
      exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
    apply Set.mem_insert_of_mem
    apply Finset.mem_biUnion.mpr
    refine ⟨z, Finset.mem_product.mpr ⟨memI hwithin.1 hwithin.2.1 (hc 0),
      memI hwithin.2.2.1 hwithin.2.2.2 (hc 1)⟩, ?_⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj)

/-- Infinite origin clusters have finite connected vertices at arbitrarily many hops. -/
theorem percolation_subset_longHop (n : ℕ) : percolationEvent ⊆ longHop n := by
  intro ω hinf
  by_contra hlong
  have hshort (y : Plane) : (hops (sites ω) y).toNat < n :=
    lt_of_not_ge (fun hy => hlong ⟨y,hy⟩)
  apply hinf
  apply (finite_window ω n).subset
  intro y hy
  change hops (sites ω) y ≠ ⊤ at hy
  have hv : y ∈ vertices (sites ω) := by
    by_contra h
    simp [hops, h] at hy
  let a : vertices (sites ω) := ⟨0, Set.mem_insert _ _⟩
  let b : vertices (sites ω) := ⟨y, hv⟩
  have hconn : (gilbert (sites ω)).Reachable a b :=
    SimpleGraph.reachable_of_edist_ne_top (by simpa [hops, hv, a, b] using hy)
  obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist
  have hl : w.length ≤ n := by
    rw [hw]
    simpa [SimpleGraph.dist, hops, hv, a, b] using (hshort y).le
  exact ⟨hv, (Geometry.straight_dist_le_walk_length w).trans (by exact_mod_cast hl)⟩

theorem percolation_null_of_sparse {lam : ℝ≥0} (h : 9 * (lam : ℝ≥0∞) < 1) :
    processLaw lam percolationEvent = 0 := by
  apply le_antisymm _ bot_le
  apply ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h)
  intro n
  exact (measure_mono (percolation_subset_longHop n)).trans (measure_longHop_le lam n)

/-- The critical intensity as defined by the infimum in the problem is at least 1/9. -/
theorem one_ninth_le_criticalIntensity : (1/9 : ℝ≥0∞) ≤ criticalIntensity := by
  apply le_sInf
  rintro t ⟨lam, rfl, hp⟩
  by_contra! hlt
  have h' : (lam : ℝ) < 1/9 := by
    simpa [ENNReal.toReal_div] using (ENNReal.toReal_lt_toReal (ENNReal.coe_ne_top (r := lam))
      (by norm_num : (1/9 : ℝ≥0∞) ≠ ⊤)).2 hlt
  have h9 : (9 : ℝ) * (lam : ℝ) < 1 := by linarith
  have h9' : 9 * (lam : ℝ≥0∞) < 1 := by exact_mod_cast h9
  exact hp.ne' (percolation_null_of_sparse h9')

end OMA.S_mo_128912.PoissonPaths
end

section
namespace OMA.S_mo_128912

open MeasureTheory
open scoped ENNReal NNReal unitInterval

/-- A countable enumeration of the inserted origin and all retained labels.
Inactive labels represent the origin, so every label always denotes a vertex. -/
abbrev VertexLabel := Option (Cell × ℕ)

noncomputable def labelPoint : VertexLabel → Sample → Plane
  | none, _ => 0
  | some (z, j), ω => if j < (ω z).1 then position z ((ω z).2 j) else 0

lemma measurable_position (z : Cell) : Measurable (position z) := by
  apply (WithLp.measurable_toLp 2 _).comp
  apply measurable_pi_lambda
  intro i
  fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop

lemma measurable_labelPoint (i : VertexLabel) : Measurable (labelPoint i) := by
  rcases i with _ | ⟨z,j⟩
  · exact measurable_const
  · change Measurable (fun ω : Sample => if j < (ω z).1 then position z ((ω z).2 j) else 0)
    apply Measurable.ite
    · exact measurableSet_lt measurable_const ((measurable_pi_apply z).fst)
    · exact (measurable_position z).comp ((measurable_pi_apply j).comp (measurable_pi_apply z).snd)
    · exact measurable_const

lemma labelPoint_mem (i : VertexLabel) (ω : Sample) : labelPoint i ω ∈ vertices (sites ω) := by
  rcases i with _ | ⟨z,j⟩
  · exact Set.mem_insert _ _
  · by_cases h : j < (ω z).1
    · exact Set.mem_insert_of_mem _ ⟨z, j, h, by simp [labelPoint, h]⟩
    · simp [labelPoint, h, vertices]

lemma exists_labelPoint_iff (ω : Sample) (x : Plane) :
    (∃ i, labelPoint i ω = x) ↔ x ∈ vertices (sites ω) := by
  constructor
  · rintro ⟨i, rfl⟩
    exact labelPoint_mem i ω
  · rintro (rfl | ⟨z,j,h,rfl⟩)
    · exact ⟨none, rfl⟩
    · exact ⟨some (z,j), by simp [labelPoint, h]⟩

/-- A bounded walk in an arbitrary graph can start with a genuine edge or an idle step. -/
private lemma edist_le_succ_iff_step {V : Type*} (G : SimpleGraph V) (u v : V) (n : ℕ) :
    G.edist u v ≤ ((n + 1 : ℕ) : ℕ∞) ↔
      ∃ z, (G.Adj u z ∨ u = z) ∧ G.edist z v ≤ (n : ℕ∞) := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top _) h)
    have hl : p.length ≤ n + 1 := by
      exact_mod_cast (show (p.length : ℕ∞) ≤ ↑(n + 1) from hp.trans_le h)
    cases p with
    | nil => exact ⟨_, Or.inr rfl, by simp⟩
    | @cons u z v huz p =>
      refine ⟨z, Or.inl huz, p.edist_le.trans ?_⟩
      exact_mod_cast (show p.length ≤ n by simpa using hl)
  · rintro ⟨z, h, hz⟩
    calc
      G.edist u v ≤ G.edist u z + G.edist z v := G.edist_triangle
      _ ≤ 1 + (n : ℕ∞) := add_le_add (SimpleGraph.edist_le_one_iff_adj_or_eq.mpr h) hz
      _ = ↑(n + 1) := by simp [add_comm]

/-- Measurable finite-chain recursion. Equality can pad a chain to any larger length. -/
def labelReach (ω : Sample) : ℕ → VertexLabel → Prop
  | 0, i => labelPoint i ω = 0
  | n + 1, i => ∃ j, dist (labelPoint i ω) (labelPoint j ω) < 1 ∧ labelReach ω n j

lemma measurableSet_labelReach (n : ℕ) (i : VertexLabel) :
    MeasurableSet {ω | labelReach ω n i} := by
  induction n generalizing i with
  | zero => exact measurableSet_eq_fun (measurable_labelPoint i) measurable_const
  | succ n ih =>
    change MeasurableSet {ω | ∃ j, dist (labelPoint i ω) (labelPoint j ω) < 1 ∧ labelReach ω n j}
    rw [Set.ofPred_exists]
    exact .iUnion fun j => (measurableSet_lt ((measurable_labelPoint i).dist (measurable_labelPoint j))
      measurable_const).inter (ih j)

noncomputable def labelVertex (ω : Sample) (i : VertexLabel) : vertices (sites ω) :=
  ⟨labelPoint i ω, labelPoint_mem i ω⟩

lemma labelReach_iff_edist (ω : Sample) (n : ℕ) (i : VertexLabel) :
    labelReach ω n i ↔ (gilbert (sites ω)).edist (labelVertex ω i) (labelVertex ω none) ≤ ↑n := by
  induction n generalizing i with
  | zero => simp [labelReach, labelVertex, labelPoint, Subtype.ext_iff]
  | succ n ih =>
    rw [edist_le_succ_iff_step]
    constructor
    · rintro ⟨j, hd, hj⟩
      refine ⟨labelVertex ω j, ?_, (ih j).mp hj⟩
      by_cases he : labelVertex ω i = labelVertex ω j
      · exact Or.inr he
      · exact Or.inl ⟨he, hd⟩
    · rintro ⟨z, hz, hd⟩
      obtain ⟨j, hj⟩ := (exists_labelPoint_iff ω z.val).mpr z.property
      have he : labelVertex ω j = z := Subtype.ext hj
      refine ⟨j, ?_, (ih j).mpr (he ▸ hd)⟩
      rcases hz with h | h
      · simpa only [hj] using (show dist (labelPoint i ω) z.val < 1 from h.2)
      · have huv : labelPoint i ω = labelPoint j ω := congrArg Subtype.val (h.trans he.symm)
        simp [huv]

/-- Every finite bound on the original extended graph distance is a countable-chain event. -/
lemma hops_le_iff_labelReach (ω : Sample) (y : Plane) (n : ℕ) :
    hops (sites ω) y ≤ ↑n ↔ ∃ i, labelPoint i ω = y ∧ labelReach ω n i := by
  classical
  by_cases hy : y ∈ vertices (sites ω)
  · obtain ⟨i, rfl⟩ := (exists_labelPoint_iff ω y).mpr hy
    rw [hops, dif_pos hy, SimpleGraph.edist_comm]
    change (gilbert (sites ω)).edist (labelVertex ω i) (labelVertex ω none) ≤ ↑n ↔ _
    constructor
    · exact fun h => ⟨i, rfl, (labelReach_iff_edist ω n i).mpr h⟩
    · rintro ⟨j, hj, hh⟩
      have he : labelVertex ω j = labelVertex ω i := Subtype.ext hj
      simpa only [← he] using (labelReach_iff_edist ω n j).mp hh
  · rw [hops, dif_neg hy]
    constructor
    · simp
    · rintro ⟨i, hi, _⟩
      exact (hy ((exists_labelPoint_iff ω y).mp ⟨i, hi⟩)).elim

lemma measurableSet_hops_le (y : Sample → Plane) (hy : Measurable y) (n : ℕ) :
    MeasurableSet {ω | hops (sites ω) (y ω) ≤ ↑n} := by
  simp only [hops_le_iff_labelReach, Set.ofPred_exists]
  exact .iUnion fun i => (measurableSet_eq_fun (measurable_labelPoint i) hy).inter
    (measurableSet_labelReach n i)

private lemma enat_eq_succ_iff (d : ℕ∞) (n : ℕ) :
    d = ↑(n + 1) ↔ d ≤ ↑(n + 1) ∧ ¬ d ≤ ↑n := by
  have hs : d < ↑(n + 1) ↔ d ≤ ↑n := by
    simpa only [Nat.cast_add, Nat.cast_one] using (ENat.lt_natCast_add_one_iff (m := d) (n := n))
  rw [le_antisymm_iff, ← hs, not_lt]

/-- The original graph distance to any measurable random point is measurable, including infinity. -/
theorem measurable_hops (y : Sample → Plane) (hy : Measurable y) :
    Measurable (fun ω => hops (sites ω) (y ω)) := by
  apply ENat.measurable_iff.mpr
  intro n
  change MeasurableSet {ω | hops (sites ω) (y ω) = ↑n}
  cases n with
  | zero => simpa using measurableSet_hops_le y hy 0
  | succ n =>
    simp only [enat_eq_succ_iff]
    exact (measurableSet_hops_le y hy (n+1)).diff (measurableSet_hops_le y hy n)

theorem measurableSet_hops_ne_top (y : Sample → Plane) (hy : Measurable y) :
    MeasurableSet {ω | hops (sites ω) (y ω) ≠ ⊤} :=
  (measurableSet_eq_fun (measurable_hops y hy) measurable_const).compl

theorem measurableSet_connectionEvent (choose : Set Plane → Plane)
    (hc : Measurable (fun ω => choose (sites ω))) : MeasurableSet (connectionEvent choose) :=
  measurableSet_hops_ne_top _ hc

/-- A cluster is infinite precisely when it meets the complement of the points named
by every finite set of labels. This remains valid for coincident marks and cell-boundary marks. -/
theorem mem_percolationEvent_iff_labels (ω : Sample) :
    ω ∈ percolationEvent ↔ ∀ F : Finset VertexLabel, ∃ i,
      hops (sites ω) (labelPoint i ω) ≠ ⊤ ∧ ∀ j ∈ F, labelPoint i ω ≠ labelPoint j ω := by
  classical
  let f (i : VertexLabel) := labelPoint i ω
  let C : Set Plane := {x | hops (sites ω) x ≠ ⊤}
  change C.Infinite ↔ ∀ F : Finset VertexLabel, ∃ i, f i ∈ C ∧ ∀ j ∈ F, f i ≠ f j
  have hsub : C ⊆ f '' Set.univ := by
    intro x hx
    have hv : x ∈ vertices (sites ω) := by
      by_contra hn
      exact hx (by simp [hops, hn])
    obtain ⟨i, hi⟩ := (exists_labelPoint_iff ω x).mpr hv
    exact ⟨i, Set.mem_univ _, hi⟩
  constructor
  · intro h F
    obtain ⟨x,hx,hF⟩ := h.exists_notMem_finset (F.image f)
    obtain ⟨i,-,rfl⟩ := hsub hx
    exact ⟨i, hx, fun j hj he => hF (Finset.mem_image.mpr ⟨j, hj, he.symm⟩)⟩
  · intro h hfin
    obtain ⟨t, -, ht, hcov⟩ := hfin.exists_subset_finite_image_eq hsub
    obtain ⟨i, hi, hneq⟩ := h ht.toFinset
    have hmem : f i ∈ f '' t := by rw [hcov]; exact hi
    obtain ⟨j, hj, he⟩ := hmem
    exact hneq j (ht.mem_toFinset.mpr hj) he.symm

theorem measurableSet_percolationEvent : MeasurableSet percolationEvent := by
  change MeasurableSet {ω | ω ∈ percolationEvent}
  simp only [mem_percolationEvent_iff_labels, Set.ofPred_forall, Set.ofPred_exists]
  refine .iInter fun F => .iUnion fun i => (measurableSet_hops_ne_top _ (measurable_labelPoint i)).inter ?_
  change MeasurableSet {ω | ∀ j ∈ F, labelPoint i ω ≠ labelPoint j ω}
  rw [Set.ofPred_forall]
  refine .iInter fun j => ?_
  by_cases hj : j ∈ F
  · simp only [hj, true_implies]
    exact (measurableSet_eq_fun (measurable_labelPoint i) (measurable_labelPoint j)).compl
  · simp [hj]


end OMA.S_mo_128912
end

section
/-! Percolation as an actual monotone function of the intensity, and its subcritical limit. -/
namespace OMA.S_mo_128912.Sprinkling

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

theorem connected_mono {s u : Set Plane} (hs : s ⊆ u) {y : Plane} (hy : hops s y ≠ ⊤) :
    hops u y ≠ ⊤ := by
  have hv : y ∈ vertices s := by by_contra h; simp [hops,h] at hy
  have hi : vertices s ⊆ vertices u := Set.insert_subset_insert hs
  have hy' : y ∈ vertices u := hi hv
  let f : gilbert s →g gilbert u :=
    { toFun := fun x => ⟨x.val, hi x.property⟩
      map_rel' := fun h => ⟨fun hxy => h.1 (Subtype.ext (congrArg (fun v : vertices u => v.val) hxy)), h.2⟩ }
  simp only [hops, dif_pos hv] at hy
  simp only [hops, dif_pos hy']
  exact SimpleGraph.edist_ne_top_iff_reachable.mpr ((SimpleGraph.reachable_of_edist_ne_top hy).map f)

theorem monotone_percolation : Monotone (fun l : ℝ≥0 => processLaw l percolationEvent) := by
  intro l r hl
  obtain ⟨t,rfl⟩ := exists_add_of_le hl
  exact probability_increasing l t (fun s => {y : Plane | hops s y ≠ ⊤}.Infinite) measurableSet_percolationEvent
    (fun s u hsu hinf => hinf.mono (fun _ hy => connected_mono hsu hy))

/-- Exact consequence of the infimum definition below threshold. -/
theorem percolation_null_of_lt_critical {l : ℝ≥0} (hl : (l : ℝ≥0∞) < criticalIntensity) :
    processLaw l percolationEvent = 0 := by
  by_contra! hn
  exact (not_le_of_gt hl) (sInf_le (show (l : ℝ≥0∞) ∈
    {t : ℝ≥0∞ | ∃ r : ℝ≥0, t = (r : ℝ≥0∞) ∧ 0 < processLaw r percolationEvent}
    from ⟨l,rfl,pos_iff_ne_zero.mpr hn⟩))

/-- Above threshold there really is a positive-probability infinite origin cluster. -/
theorem percolation_pos_of_critical_lt {l : ℝ≥0} (hl : criticalIntensity < l) :
    0 < processLaw l percolationEvent := by
  obtain ⟨t,⟨r,rfl,hr⟩,ht⟩ := sInf_lt_iff.mp hl
  exact hr.trans_le (monotone_percolation (by exact_mod_cast ht.le))

theorem measurableSet_longHop (n : ℕ) : MeasurableSet (PoissonPaths.longHop n) := by
  rcases n.eq_zero_or_pos with rfl|hn
  · have he : PoissonPaths.longHop 0 = univ := by ext ω; exact iff_true_intro ⟨0,Nat.zero_le _⟩
    rw [he]; exact MeasurableSet.univ
  have he : PoissonPaths.longHop n =
      ⋃ i : VertexLabel, {ω | n ≤ (hops (sites ω) (labelPoint i ω)).toNat} := by
    ext ω
    constructor
    · rintro ⟨y,hy⟩
      have hvertex : y ∈ vertices (sites ω) := by
        by_contra h
        simp [hops,h] at hy
        omega
      obtain ⟨i, rfl⟩ := (exists_labelPoint_iff ω y).mpr hvertex
      exact mem_iUnion.mpr ⟨i,hy⟩
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact ⟨labelPoint i ω,hi⟩
  rw [he]
  exact .iUnion fun i => measurableSet_le measurable_const
    ((measurable_of_countable ENat.toNat).comp (measurable_hops _ (measurable_labelPoint i)))

theorem percolation_eq_iInter_longHop : percolationEvent = ⋂ n, PoissonPaths.longHop n := by
  ext ω
  constructor
  · intro h
    exact mem_iInter.mpr fun n => PoissonPaths.percolation_subset_longHop n h
  · intro h
    by_contra hf
    have hfin : {y : Plane | hops (sites ω) y ≠ ⊤}.Finite := by simpa [percolationEvent] using hf
    obtain ⟨k,hk⟩ := (hfin.image (fun y => (hops (sites ω) y).toNat)).bddAbove
    obtain ⟨y,hy⟩ := mem_iInter.mp h (k+1)
    have hyt : hops (sites ω) y ≠ ⊤ := by intro he; simp [he] at hy
    exact (Nat.not_succ_le_self k) (hy.trans (hk ⟨y,hyt,rfl⟩))

theorem tendsto_longHop_percolation (l : ℝ≥0) :
    Tendsto (fun n => processLaw l (PoissonPaths.longHop n)) atTop (𝓝 (processLaw l percolationEvent)) := by
  rw [percolation_eq_iInter_longHop]
  exact tendsto_measure_iInter_atTop (fun n => (measurableSet_longHop n).nullMeasurableSet)
    (fun n m hnm _ ⟨y,hy⟩ => ⟨y,hnm.trans hy⟩) ⟨0,measure_ne_top _ _⟩

/-- Uniform over all endpoints, with no asserted decay rate. -/
theorem tendsto_longHop_zero_subcritical {l : ℝ≥0} (hl : (l : ℝ≥0∞) < criticalIntensity) :
    Tendsto (fun n => processLaw l (PoissonPaths.longHop n)) atTop (𝓝 0) := by
  simpa only [percolation_null_of_lt_critical hl] using tendsto_longHop_percolation l

end OMA.S_mo_128912.Sprinkling
end

section
/-! A union bound over random points from the proved insertion formula. -/
namespace OMA.S_mo_128912.Mecke

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

/-- Some retained mark in the finite cell window has the specified full-configuration property. -/
def witnessed (S : Finset Cell) (B : Plane → Set Plane → Prop) : Set Sample :=
  {ω | ∃ z ∈ S, ∃ j < (ω z).1, B (position z ((ω z).2 j)) (sites ω)}

/-- A two-point bound for each inserted location yields a union bound in the true
unconditioned process, with cost λ times the number of unit cells in the window. -/
theorem measure_witnessed_le_ae (lam : ℝ≥0) (S : Finset Cell) (B : Plane → Set Plane → Prop)
    (hB : ∀ z ∈ S, MeasurableSet {p : Mark × Sample | B (position z p.1) (sites p.2)})
    (q : ℝ≥0∞)
    (hpalm : ∀ z ∈ S, ∀ᵐ u : Mark ∂markLaw, processLaw lam
      {ω | B (position z u) (insert (position z u) (sites ω))} ≤ q) :
    processLaw lam (witnessed S B) ≤ (lam : ℝ≥0∞) * S.card * q := by
  classical
  let F := fun x s => if B x s then (1 : ℝ≥0∞) else 0
  have hF z (hz : z ∈ S) : Measurable (fun p : Mark × Sample => F (position z p.1) (sites p.2)) :=
    Measurable.ite (hB z hz) measurable_const measurable_const
  let X := fun ω => ∑ z ∈ S, cellSum z (fun u s => F (position z u) s) ω
  have hX : Measurable X := Finset.measurable_fun_sum _ (fun z hz => measurable_cellSum z _ (hF z hz))
  have hle (ω : Sample) (hω : ω ∈ witnessed S B) : 1 ≤ X ω := by
    obtain ⟨z,hz,j,hj,h⟩ := hω
    have h1 : 1 ≤ cellSum z (fun u s => F (position z u) s) ω := by
      unfold cellSum
      have hsingle := Finset.single_le_sum (s := Finset.range (ω z).1)
        (f := fun k => F (position z ((ω z).2 k)) (sites ω))
        (fun _ _ => zero_le) (Finset.mem_range.mpr hj)
      simpa only [F, if_pos h] using hsingle
    exact h1.trans (Finset.single_le_sum (f := fun a => cellSum a (fun u s => F (position a u) s) ω) (fun _ _ => zero_le) hz)
  have hpoint z (hz : z ∈ S) : ∀ᵐ u : Mark ∂markLaw, (∫⁻ ω,
      F (position z u) (insert (position z u) (sites ω)) ∂processLaw lam) ≤ q := by
    filter_upwards [hpalm z hz] with u hu
    apply le_trans _ hu
    apply lintegral_le_meas
    · intro ω
      by_cases h : B (position z u) (insert (position z u) (sites ω)) <;> simp [F, h]
    · intro ω h
      exact if_neg h
  calc
    _ ≤ ∫⁻ ω, X ω ∂processLaw lam := meas_le_lintegral₀ hX.aemeasurable hle
    _ = (lam : ℝ≥0∞) * ∑ z ∈ S, ∫⁻ u, ∫⁻ ω,
        F (position z u) (insert (position z u) (sites ω)) ∂processLaw lam ∂markLaw :=
      finite_window_mecke lam S F hF
    _ ≤ (lam : ℝ≥0∞) * ∑ _z ∈ S, q := by
      gcongr with z hz
      exact (lintegral_mono_ae (hpoint z hz)).trans_eq (by simp)
    _ = _ := by simp [mul_assoc]

theorem measure_witnessed_le (lam : ℝ≥0) (S : Finset Cell) (B : Plane → Set Plane → Prop)
    (hB : ∀ z ∈ S, MeasurableSet {p : Mark × Sample | B (position z p.1) (sites p.2)})
    (q : ℝ≥0∞) (hpalm : ∀ z ∈ S, ∀ u : Mark, processLaw lam
      {ω | B (position z u) (insert (position z u) (sites ω))} ≤ q) :
    processLaw lam (witnessed S B) ≤ (lam : ℝ≥0∞) * S.card * q :=
  measure_witnessed_le_ae lam S B hB q (fun z hz => Filter.Eventually.of_forall (hpalm z hz))

/-- Unit cells whose closed square can meet the radius-N disk. -/
noncomputable def cellBox (N : ℕ) : Finset Cell :=
  (Finset.Icc (-(N : ℤ)-1) (N : ℤ)) ×ˢ (Finset.Icc (-(N : ℤ)-1) (N : ℤ))

@[simp] theorem card_cellBox (N : ℕ) : (cellBox N).card = (2*N+2)^2 := by
  simp only [cellBox, Finset.card_product, Int.card_Icc, pow_two]
  have h : ((N : ℤ) + 1 - (-((N : ℤ))-1)).toNat = 2*N+2 := by omega
  rw [h]

theorem cellBox_of_near (N : ℕ) (z : Cell) (u : Mark) (h : dist 0 (position z u) ≤ (N : ℝ)) :
    z ∈ cellBox N := by
  let y := position z u
  have hwithin := PoissonPaths.position_inCell z u
  have hc (i : Fin 2) : |y i| ≤ (N : ℝ) := by
    have h0 := (PiLp.dist_apply_le (0 : Plane) y i).trans h
    simpa [Real.dist_eq] using h0
  have bound {k : ℤ} {x : ℝ} (h1 : (k : ℝ) ≤ x) (h2 : x ≤ k+1) (h3 : |x| ≤ (N : ℝ)) :
      k ∈ Finset.Icc (-(N : ℤ)-1) (N : ℤ) := by
    obtain ⟨hl, hu⟩ := abs_le.mp h3
    have hlo : -(N : ℝ)-1 ≤ k := by linarith
    have hhi : (k : ℝ) ≤ N := by linarith
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  exact Finset.mem_product.mpr ⟨bound hwithin.1 hwithin.2.1 (hc 0),
    bound hwithin.2.2.1 hwithin.2.2.2 (hc 1)⟩

end OMA.S_mo_128912.Mecke
end

section
/-! The ordinary Euclidean one-arm event for the original infinite Gilbert graph. -/

namespace OMA.S_mo_128912.Sprinkling

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

def oneArm (r : ℝ) (s : Set Plane) : Prop :=
  ∃ y : Plane, r ≤ dist 0 y ∧ hops s y ≠ ⊤

theorem oneArm_mono (r : ℝ) {s t : Set Plane} (h : s ⊆ t) :
    oneArm r s → oneArm r t := fun ⟨y,hy,hc⟩ => ⟨y,hy,connected_mono h hc⟩

theorem measurableSet_oneArm (r : ℝ) : MeasurableSet {ω : Sample | oneArm r (sites ω)} := by
  have he : {ω : Sample | oneArm r (sites ω)} =
      ⋃ i : VertexLabel, {ω | r ≤ dist 0 (labelPoint i ω) ∧ hops (sites ω) (labelPoint i ω) ≠ ⊤} := by
    ext ω
    constructor
    · rintro ⟨y,hy,hc⟩
      have hv : y ∈ vertices (sites ω) := by by_contra h; simp [hops,h] at hc
      obtain ⟨i,rfl⟩ := (exists_labelPoint_iff ω y).mpr hv
      exact mem_iUnion.mpr ⟨i,hy,hc⟩
    · intro h
      obtain ⟨i,hy,hc⟩ := mem_iUnion.mp h
      exact ⟨labelPoint i ω,hy,hc⟩
  rw [he]
  exact .iUnion fun i => (measurableSet_le measurable_const
    (measurable_const.dist (measurable_labelPoint i))).inter (measurableSet_hops_ne_top _ (measurable_labelPoint i))

private theorem transfer_walk_to_crossing {s t : Set Plane} {r : ℝ}
    (hkeep : ∀ x ∈ vertices s, dist 0 x ≤ r+1 → x ∈ vertices t)
    {u v : vertices s} (w : (gilbert s).Walk u v)
    (hu : u.val ∈ vertices t) (hv : r ≤ dist 0 v.val) :
    ∃ z : vertices t, r ≤ dist 0 z.val ∧ (gilbert t).Reachable ⟨u.val,hu⟩ z := by
  induction w with
  | @nil a => exact ⟨⟨a.val,hu⟩,hv,SimpleGraph.Reachable.rfl⟩
  | @cons a b c hab w ih =>
    by_cases ha : r ≤ dist 0 a.val
    · exact ⟨⟨a.val,hu⟩,ha,SimpleGraph.Reachable.rfl⟩
    have hb : b.val ∈ vertices t := hkeep _ b.property (by
      have hd : dist a.val b.val < 1 := hab.2
      linarith [dist_triangle (0 : Plane) a.val b.val])
    obtain ⟨z,hz,hc⟩ := ih hb hv
    have he : (gilbert t).Adj ⟨a.val,hu⟩ ⟨b.val,hb⟩ :=
      ⟨fun h => hab.1 (Subtype.ext (congrArg (fun x : vertices t => x.val) h)),hab.2⟩
    exact ⟨z,hz,he.reachable.trans hc⟩

/-- Only the vertices through the first crossing and its incoming edge are needed. -/
theorem oneArm_of_local_inclusion {s t : Set Plane} {r : ℝ}
    (hkeep : ∀ x ∈ vertices s, dist 0 x ≤ r+1 → x ∈ vertices t) :
    oneArm r s → oneArm r t := by
  rintro ⟨y,hy,hc⟩
  have hv : y ∈ vertices s := by by_contra h; simp [hops,h] at hc
  have hco : (gilbert s).Reachable ⟨0,Set.mem_insert _ _⟩ ⟨y,hv⟩ :=
    SimpleGraph.reachable_of_edist_ne_top (by simpa [hops,hv] using hc)
  obtain ⟨w⟩ := hco
  obtain ⟨z,hz,hr⟩ := transfer_walk_to_crossing hkeep w (Set.mem_insert _ _) hy
  refine ⟨z.val,hz,?_⟩
  simpa [hops,z.property] using SimpleGraph.edist_ne_top_iff_reachable.mpr hr

private theorem vertices_in_ball_of_agree {N : ℕ} {ω η : Sample}
    (he : ∀ i ∈ Mecke.cellBox (N+1), ω i = η i)
    (x : Plane) (hx : x ∈ vertices (sites ω)) (hd : dist 0 x ≤ (N : ℝ)+1) :
    x ∈ vertices (sites η) := by
  rcases Set.mem_insert_iff.mp hx with rfl|⟨i,j,hj,rfl⟩
  · exact Set.mem_insert _ _
  · have hi := Mecke.cellBox_of_near (N+1) i ((ω i).2 j) (by simpa using hd)
    exact Set.mem_insert_of_mem _ ⟨i,j,he i hi ▸ hj,by rw [he i hi]⟩

/-- Even with repeated marks or marks on cell boundaries, the infinite-volume
one-arm event is determined by a finite set of the original cell variables. -/
theorem oneArm_dependsOn (N : ℕ) :
    DependsOn (fun ω : Sample => oneArm (N : ℝ) (sites ω)) (Mecke.cellBox (N+1) : Set Cell) := by
  intro ω η h
  exact propext ⟨oneArm_of_local_inclusion (vertices_in_ball_of_agree h),
    oneArm_of_local_inclusion (vertices_in_ball_of_agree fun i hi => (h i hi).symm)⟩

/-- Russo's exact common-intensity right derivative of the real Euclidean one-arm probability. -/
theorem oneArm_russo_right (l : ℝ≥0) (N : ℕ) :
    Tendsto (fun h : ℝ => ((processLaw (l + h.toNNReal)).real {ω | oneArm (N : ℝ) (sites ω)} -
      (processLaw l).real {ω | oneArm (N : ℝ) (sites ω)}) / h) (𝓝[>] 0)
      (𝓝 (∑ z ∈ Mecke.cellBox (N+1), (processLaw l).real (pivotal (oneArm (N : ℝ)) z))) :=
  finite_window_russo_right l _ _ (measurableSet_oneArm _) (fun _ _ h => oneArm_mono _ h) (oneArm_dependsOn N)

theorem percolation_eq_iInter_oneArm :
    percolationEvent = ⋂ n : ℕ, {ω | oneArm (n : ℝ) (sites ω)} := by
  ext ω
  constructor
  · intro hi
    apply mem_iInter.mpr
    intro n
    by_contra hn
    apply hi
    apply (PoissonPaths.finite_window ω n).subset
    intro y hy
    change hops (sites ω) y ≠ ⊤ at hy
    have hv : y ∈ vertices (sites ω) := by by_contra h; simp [hops,h] at hy
    exact ⟨hv,le_of_lt (lt_of_not_ge fun h => hn ⟨y,h,hy⟩)⟩
  · intro ha
    by_contra hf
    have hfin : {y : Plane | hops (sites ω) y ≠ ⊤}.Finite := by simpa [percolationEvent] using hf
    obtain ⟨b,hb⟩ := (hfin.image (fun y => dist (0 : Plane) y)).bddAbove
    obtain ⟨n,hn⟩ := exists_nat_gt b
    obtain ⟨y,hr,hy⟩ := mem_iInter.mp ha n
    exact (not_le_of_gt hn) (hr.trans (hb ⟨y,hy,rfl⟩))

theorem tendsto_oneArm_percolation (l : ℝ≥0) :
    Tendsto (fun n : ℕ => processLaw l {ω | oneArm (n : ℝ) (sites ω)})
      atTop (𝓝 (processLaw l percolationEvent)) := by
  rw [percolation_eq_iInter_oneArm]
  exact tendsto_measure_iInter_atTop (fun n => (measurableSet_oneArm n).nullMeasurableSet)
    (fun n m h _ ⟨y,hy,hc⟩ => ⟨y,(Nat.cast_le.mpr h).trans hy,hc⟩) ⟨0,measure_ne_top _ _⟩

end OMA.S_mo_128912.Sprinkling
end

section
/-! The intensity appearing in the insertion formula is Euclidean area. -/
namespace OMA.S_mo_128912.Mecke

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

def cellSquare (z : Cell) : Set Plane := {x | PoissonPaths.InCell x z}

theorem measurableSet_cellSquare (z : Cell) : MeasurableSet (cellSquare z) := by
  have h (i : Fin 2) : Measurable (fun x : Plane => x i) :=
    (measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)
  exact (measurableSet_le measurable_const (h 0)).inter
    ((measurableSet_le (h 0) measurable_const).inter
      ((measurableSet_le measurable_const (h 1)).inter (measurableSet_le (h 1) measurable_const)))

/-- A cell's uniform mark is pushed forward by the exact official position map to
Lebesgue area restricted to the corresponding closed unit square. -/
theorem position_preserving_area (z : Cell) :
    MeasurePreserving (position z) markLaw (volume.restrict (cellSquare z)) := by
  let g := fun p : ℝ × ℝ => (!₂[(z.1 : ℝ) + p.1, (z.2 : ℝ) + p.2] : Plane)
  let U : Set (ℝ × ℝ) := (Icc 0 1) ×ˢ (Icc 0 1)
  have hg : MeasurePreserving g volume volume := by
    have hadd := (measurePreserving_add_left (volume : Measure ℝ) (z.1 : ℝ)).prod
      (measurePreserving_add_left (volume : Measure ℝ) (z.2 : ℝ))
    have hh := (PiLp.volume_preserving_toLp (Fin 2)).comp
      ((volume_preserving_finTwoArrow ℝ).symm.comp hadd)
    convert! hh using 1
  have hpre : g ⁻¹' cellSquare z = U := by
    ext p
    change (((z.1 : ℝ) ≤ z.1+p.1 ∧ z.1+p.1 ≤ z.1+1 ∧
      (z.2 : ℝ) ≤ z.2+p.2 ∧ z.2+p.2 ≤ z.2+1) ↔
      (0 ≤ p.1 ∧ p.1 ≤ 1) ∧ 0 ≤ p.2 ∧ p.2 ≤ 1)
    simp [and_assoc]
  have hR := hg.restrict_preimage (measurableSet_cellSquare z)
  rw [hpre] at hR
  have hu : MeasurePreserving (fun u : Mark => ((u.1 : ℝ),(u.2 : ℝ))) markLaw
      ((volume : Measure (ℝ × ℝ)).restrict U) := by
    have hi := unitInterval.measurePreserving_coe.prod unitInterval.measurePreserving_coe
    rw [Measure.prod_restrict] at hi
    exact hi
  exact hR.comp hu

/-- Finite-window Mecke in geometric coordinates with planar volume on the right. -/
theorem finite_window_mecke_area (lam : ℝ≥0) (S : Finset Cell) (F : Plane → Set Plane → ℝ≥0∞)
    (hF : ∀ z ∈ S, Measurable (fun p : Mark × Sample => F (position z p.1) (sites p.2)))
    (hG : Measurable (fun x : Plane => ∫⁻ ω, F x (insert x (sites ω)) ∂processLaw lam)) :
    (∫⁻ ω, ∑ z ∈ S, cellSum z (fun u s => F (position z u) s) ω ∂processLaw lam) =
      (lam : ℝ≥0∞) * ∑ z ∈ S, ∫⁻ x in cellSquare z,
        ∫⁻ ω, F x (insert x (sites ω)) ∂processLaw lam ∂volume := by
  rw [finite_window_mecke lam S F hF]
  apply congrArg ((lam : ℝ≥0∞)* ·)
  exact Finset.sum_congr rfl (fun z _ => (position_preserving_area z).lintegral_comp hG)

end OMA.S_mo_128912.Mecke
end

section
open MeasureTheory Set
open scoped ENNReal NNReal unitInterval

namespace OMA.S_mo_128912.Mecke

/-- A half-open unit square indexed by the coordinatewise floor. -/
def tile (z : Cell) : Set Plane := {x | (⌊x 0⌋, ⌊x 1⌋) = z}

lemma measurableSet_tile (z : Cell) : MeasurableSet (tile z) := by
  have h (i : Fin 2) : Measurable (fun x : Plane => x i) :=
    (measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)
  exact (measurableSet_eq_fun ((Int.measurable_floor.comp (h 0)).prodMk (Int.measurable_floor.comp (h 1))) measurable_const)

lemma tile_subset_cellSquare (z : Cell) : tile z ⊆ cellSquare z := by
  intro x hx
  change (⌊x 0⌋, ⌊x 1⌋) = z at hx
  subst z
  exact ⟨Int.floor_le _, (Int.lt_floor_add_one _).le, Int.floor_le _, (Int.lt_floor_add_one _).le⟩

lemma ae_mem_tile (z : Cell) : ∀ᵐ u ∂markLaw, position z u ∈ tile z := by
  have h1 : ∀ᵐ a : unitInterval ∂volume, a ≠ 1 := volume.ae_ne 1
  have hx : ∀ᵐ u ∂markLaw, u.1 ≠ 1 := (measurePreserving_fst ..).quasiMeasurePreserving.ae h1
  have hy : ∀ᵐ u ∂markLaw, u.2 ≠ 1 := (measurePreserving_snd ..).quasiMeasurePreserving.ae h1
  filter_upwards [hx,hy] with u hu hv
  have hf (k : ℤ) (w : unitInterval) (hw : w ≠ 1) : ⌊(k:ℝ)+(w:ℝ)⌋ = k := by
    apply Int.floor_eq_iff.mpr
    have hw' : (w:ℝ) < 1 := lt_of_le_of_ne w.2.2 fun he => hw (Subtype.ext he)
    exact ⟨le_add_of_nonneg_right w.2.1, by linarith⟩
  change (⌊(z.1:ℝ)+(u.1:ℝ)⌋, ⌊(z.2:ℝ)+(u.2:ℝ)⌋) = z
  rw [hf _ _ hu, hf _ _ hv]

lemma mark_probability_eq_tile (z : Cell) {U : Set Plane} (hU : MeasurableSet U) :
    markLaw (position z ⁻¹' U) = volume (U ∩ tile z) := by
  have hd : (position z ⁻¹' U) =ᵐ[markLaw] (position z ⁻¹' (U ∩ tile z)) := by
    filter_upwards [ae_mem_tile z] with u hu
    exact propext ⟨fun h => ⟨h,hu⟩, fun h => h.1⟩
  rw [measure_congr hd, (position_preserving_area z).measure_preimage
    (hU.inter (measurableSet_tile z)).nullMeasurableSet,
    Measure.restrict_apply (hU.inter (measurableSet_tile z))]
  exact congrArg volume (Set.inter_eq_self_of_subset_left (fun _ hx => tile_subset_cellSquare z hx.2))

/-- Summing the fraction of each cell that hits a region cannot exceed its area. -/
theorem sum_mark_probabilities_le_area (S : Finset Cell) {U : Set Plane} (hU : MeasurableSet U) :
    ∑ z ∈ S, markLaw (position z ⁻¹' U) ≤ volume U := by
  simp_rw [mark_probability_eq_tile _ hU]
  have hi : (S : Set Cell).PairwiseDisjoint (fun z => U ∩ tile z) := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hij (hx.2.symm.trans hy.2)
  rw [← measure_biUnion_finset hi (fun z _ => hU.inter (measurableSet_tile z))]
  exact measure_mono (by simp only [Set.iUnion_subset_iff]; exact fun _ _ => Set.inter_subset_left)

end OMA.S_mo_128912.Mecke
end

section
/-! Exact costs of adaptive deletion on a bounded cell window, and exponential
moments of the number of labels in that window under the given Poisson law. -/

namespace OMA.S_mo_128912.Geometry

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

abbrev Label := Cell × ℕ
abbrev Coins := Label → Bool

noncomputable def fairBits : Measure Coins :=
  Measure.infinitePi (fun _ : Label => uniformOn (Set.univ : Set Bool))

private instance LocalThinning_inst_1 : IsProbabilityMeasure fairBits := by unfold fairBits; infer_instance

/-- An arbitrary prescribed decision for each of N distinct labels has probability 2⁻ᴺ. -/
theorem prescribed_retention_probability (F : Finset Label) (keep : Label → Bool) :
    fairBits {b | ∀ i ∈ F, b i = keep i} = (2 : ℝ≥0∞)⁻¹ ^ F.card := by
  change fairBits ((F : Set Label).pi (fun i => {keep i})) = _
  rw [fairBits, Measure.infinitePi_pi (fun _ : Label => uniformOn (Set.univ : Set Bool))
    (s := F) (t := fun i => {keep i}) (fun _ _ => measurableSet_singleton _)]
  have hm (i : Label) : uniformOn (Set.univ : Set Bool) {keep i} = (2 : ℝ≥0∞)⁻¹ := by
    rw [uniformOn_univ]
    simp
  simp only [hm, Finset.prod_const]

/-- The chosen pattern, including the set of labels that need to be fixed, can
depend on the whole original configuration. No measurable particular pattern
selector is required, since the estimate is fibrewise. -/
theorem adaptive_surgery_cost {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    {A : Set Ω} (hA : MeasurableSet A) {E : Set (Ω × Coins)} (hE : MeasurableSet E)
    (N : Ω → ℕ)
    (force : ∀ ω ∈ A, ∃ (F : Finset Label) (keep : Label → Bool), F.card ≤ N ω ∧
      {b | ∀ i ∈ F, b i = keep i} ⊆ Prod.mk ω ⁻¹' E) :
    ∫⁻ ω in A, (2 : ℝ≥0∞)⁻¹ ^ N ω ∂μ ≤ (μ.prod fairBits) E := by
  rw [Measure.prod_apply hE]
  apply (setLIntegral_mono' hA ?_).trans (setLIntegral_le_lintegral A _)
  intro ω hω
  obtain ⟨F, keep, hcard, hf⟩ := force ω hω
  calc
    (2 : ℝ≥0∞)⁻¹ ^ N ω ≤ (2 : ℝ≥0∞)⁻¹ ^ F.card :=
      pow_le_pow_right_of_le_one' (by norm_num) hcard
    _ = fairBits {b | ∀ i ∈ F, b i = keep i} := (prescribed_retention_probability F keep).symm
    _ ≤ _ := measure_mono hf

/-- Sum of the actual Poisson counts in a finite collection of unit cells. -/
def windowCount (F : Finset Cell) (ω : Sample) : ℕ := ∑ z ∈ F, (ω z).1

theorem measurable_windowCount (F : Finset Cell) : Measurable (windowCount F) := by
  unfold windowCount
  fun_prop

private instance LocalThinning_inst_2 (lam : ℝ≥0) : IsProbabilityMeasure (cellLaw lam) := by
  unfold cellLaw
  infer_instance

/-- Exact exponential tilt of a Poisson singleton between intensities λ and tλ. -/
theorem poisson_tilt_singleton (lam t : ℝ≥0) (n : ℕ) :
    (t : ℝ≥0∞)^n * poissonMeasure lam {n} =
      ENNReal.ofReal (Real.exp (((t : ℝ) - 1) * (lam : ℝ))) * poissonMeasure (t * lam) {n} := by
  rw [poissonMeasure_singleton, poissonMeasure_singleton, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast
  rw [mul_pow]
  have hpow := Real.exp_add (((t : ℝ) - 1) * (lam : ℝ)) (-((t : ℝ) * (lam : ℝ)))
  have he : Real.exp (((t : ℝ) - 1) * (lam : ℝ)) * Real.exp (-((t : ℝ) * (lam : ℝ))) =
      Real.exp (-(lam : ℝ)) := by rw [← hpow]; congr 1; ring
  rw [← he]
  ring

theorem poisson_probability_generating_function (lam t : ℝ≥0) :
    ∫⁻ n : ℕ, (t : ℝ≥0∞)^n ∂poissonMeasure lam =
      ENNReal.ofReal (Real.exp (((t : ℝ) - 1) * (lam : ℝ))) := by
  rw [lintegral_countable']
  simp_rw [poisson_tilt_singleton]
  rw [ENNReal.tsum_mul_left]
  have hm : ∑' n : ℕ, poissonMeasure (t * lam) {n} = 1 := by
    simpa using (lintegral_countable' (μ := poissonMeasure (t * lam))
      (fun _ : ℕ => (1 : ℝ≥0∞))).symm
  rw [hm, mul_one]

theorem window_probability_generating_function (lam t : ℝ≥0) (F : Finset Cell) :
    ∫⁻ ω, (t : ℝ≥0∞)^(windowCount F ω) ∂processLaw lam =
      (ENNReal.ofReal (Real.exp (((t : ℝ) - 1) * (lam : ℝ)))) ^ F.card := by
  classical
  let D (c : CellSample) := (t : ℝ≥0∞)^c.1
  have hD : Measurable D :=
    (Measurable.of_discrete : Measurable (fun n : ℕ => (t : ℝ≥0∞)^n)).comp measurable_fst
  have hsingle : ∫⁻ c, D c ∂cellLaw lam =
      ENNReal.ofReal (Real.exp (((t : ℝ) - 1) * (lam : ℝ))) := by
    calc
      _ = ∫⁻ n : ℕ, (t : ℝ≥0∞)^n ∂poissonMeasure lam :=
        (measurePreserving_fst (μ := poissonMeasure lam)
          (ν := Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval).prod volume))).lintegral_comp
            (Measurable.of_discrete)
      _ = _ := poisson_probability_generating_function lam t
  let Y (f : F → CellSample) := ∏ i : F, D (f i)
  have hY : Measurable Y := by unfold Y; fun_prop
  have hrestrict (ω : Sample) : (t : ℝ≥0∞)^windowCount F ω = Y (F.restrict ω) := by
    symm
    change ∏ i : F, (t : ℝ≥0∞) ^ (ω i).1 = _
    rw [Finset.prod_coe_sort F (fun z : Cell => (t : ℝ≥0∞)^((ω z).1)), Finset.prod_pow_eq_pow_sum]
    rfl
  simp_rw [hrestrict]
  change (∫⁻ ω, Y (F.restrict ω) ∂Measure.infinitePi (fun _ : Cell => cellLaw lam)) = _
  rw [lintegral_restrict_infinitePi (fun _ : Cell => cellLaw lam) hY]
  change (∫⁻ f : F → CellSample, ∏ i ∈ Finset.univ, D (f i) ∂Measure.pi
    (fun _ : F => cellLaw lam)) = _
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
    (fun i (f : F → CellSample) => D (f i))
    (iIndepFun_pi (fun _ : F => hD.aemeasurable))
    (fun i => hD.comp (measurable_pi_apply i))]
  have each (i : F) : ∫⁻ f : F → CellSample, D (f i) ∂Measure.pi (fun _ : F => cellLaw lam) =
      ENNReal.ofReal (Real.exp (((t : ℝ) - 1) * (lam : ℝ))) :=
    ((measurePreserving_eval (fun _ : F => cellLaw lam) i).lintegral_comp hD).trans hsingle
  simp [each]

/-- Hölder's inequality controls the loss on an arbitrary event, without any
independence between the event and the number of points that need to be fixed. -/
theorem holder_surgery_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Set Ω) (N : Ω → ℕ) (hN : Measurable N) {p q : ℝ} (hpq : p.HolderConjugate q) :
    μ A ≤ (∫⁻ ω in A, (2 : ℝ≥0∞)⁻¹ ^ N ω ∂μ)^(1 / p) *
      (∫⁻ ω, ((2 : ℝ≥0∞)^(q / p))^(N ω) ∂μ)^(1 / q) := by
  let f (n : ℕ) := (2 : ℝ≥0∞) ^ (-(1 / p) * (n : ℝ))
  let g (n : ℕ) := (2 : ℝ≥0∞) ^ ((1 / p) * (n : ℝ))
  have hfg (n : ℕ) : f n * g n = 1 := by
    dsimp [f, g]
    rw [← ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
    ring_nf
    simp
  have hf (n : ℕ) : (f n)^p = (2 : ℝ≥0∞)⁻¹ ^ n := by
    dsimp [f]
    rw [← ENNReal.rpow_mul]
    have h : -(1 / p) * (n : ℝ) * p = -(n : ℝ) := by field_simp [hpq.ne_zero]
    rw [h, ENNReal.rpow_neg, ENNReal.rpow_natCast, ENNReal.inv_pow]
  have hg (n : ℕ) : (g n)^q = ((2 : ℝ≥0∞)^(q / p))^n := by
    dsimp [g]
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    congr 1
    ring
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict A) hpq
    ((Measurable.of_discrete (f := f)).comp hN).aemeasurable
    ((Measurable.of_discrete (f := g)).comp hN).aemeasurable
  change (∫⁻ ω in A, f (N ω) * g (N ω) ∂μ) ≤
    (∫⁻ ω in A, (f (N ω))^p ∂μ)^(1/p) * (∫⁻ ω in A, (g (N ω))^q ∂μ)^(1/q) at hH
  simp_rw [hfg, hf, hg] at hH
  simp only [lintegral_const, Measure.restrict_apply_univ, one_mul] at hH
  apply hH.trans
  exact mul_le_mul_right (ENNReal.rpow_le_rpow (setLIntegral_le_lintegral A _) (div_nonneg zero_le_one hpq.symm.nonneg)) _

/-- The Holder estimate needs only an upper bound on the integrated section
cost. It therefore also applies to a measurable cover of an arbitrary arm set. -/
theorem finite_window_cost_bound (lam : ℝ≥0) (F : Finset Cell) (A : Set Sample)
    {p q : ℝ} (hpq : p.HolderConjugate q) (w : ℝ≥0∞)
    (hc : (∫⁻ ω in A, (2 : ℝ≥0∞)⁻¹ ^ windowCount F ω ∂processLaw lam) ≤ w) :
    (processLaw lam A)^p ≤ w *
      ((ENNReal.ofReal (Real.exp ((((2 : ℝ)^(q / p)) - 1) * (lam : ℝ))))^F.card)^(p / q) := by
  have hqp : 0 ≤ q / p := div_nonneg hpq.symm.nonneg hpq.nonneg
  let t : ℝ≥0 := (2 : ℝ≥0)^(q / p)
  have ht : (t : ℝ≥0∞) = (2 : ℝ≥0∞)^(q / p) := ENNReal.coe_rpow_of_nonneg _ hqp
  have htr : (t : ℝ) = (2 : ℝ)^(q / p) := NNReal.coe_rpow _ _
  let M := (ENNReal.ofReal (Real.exp ((((2 : ℝ)^(q / p)) - 1) * (lam : ℝ))))^F.card
  have hm : (∫⁻ ω, ((2 : ℝ≥0∞)^(q / p))^(windowCount F ω) ∂processLaw lam) = M := by
    rw [← ht, window_probability_generating_function, htr]
  have hh := holder_surgery_bound (processLaw lam) A (windowCount F) (measurable_windowCount F) hpq
  rw [hm] at hh
  have hs := hh.trans (mul_le_mul_left (ENNReal.rpow_le_rpow hc (div_nonneg zero_le_one hpq.nonneg)) _)
  have hpow := ENNReal.rpow_le_rpow hs hpq.nonneg
  rw [ENNReal.mul_rpow_of_nonneg _ _ hpq.nonneg, ← ENNReal.rpow_mul,
    one_div_mul_cancel hpq.ne_zero, ENNReal.rpow_one, ← ENNReal.rpow_mul] at hpow
  have he : 1 / q * p = p / q := by ring
  rw [he] at hpow
  exact hpow

/-- An event obtained by a configuration-dependent deletion keeps every exponent
up to an arbitrarily small multiplicative loss p>1. The constant is the exact
moment of the true finite-window Poisson count. -/
theorem finite_window_surgery_bound (lam : ℝ≥0) (F : Finset Cell)
    {A : Set Sample} (hA : MeasurableSet A) {E : Set (Sample × Coins)} (hE : MeasurableSet E)
    {p q : ℝ} (hpq : p.HolderConjugate q)
    (force : ∀ ω ∈ A, ∃ (J : Finset Label) (keep : Label → Bool), J.card ≤ windowCount F ω ∧
      {b | ∀ i ∈ J, b i = keep i} ⊆ Prod.mk ω ⁻¹' E) :
    (processLaw lam A)^p ≤ ((processLaw lam).prod fairBits) E *
      ((ENNReal.ofReal (Real.exp ((((2 : ℝ)^(q / p)) - 1) * (lam : ℝ))))^F.card)^(p / q) := by
  exact finite_window_cost_bound lam F A hpq _
    (adaptive_surgery_cost (processLaw lam) hA hE (windowCount F) force)

end OMA.S_mo_128912.Geometry
end

section
/-! The probability of avoiding a bounded Borel region is its homogeneous
Poisson void probability, even for regions cutting across the sample cells. -/

namespace OMA.S_mo_128912.Mecke

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

def avoids (U : Set Plane) (ω : Sample) : Prop := Disjoint (sites ω) U

private def cellAvoid (z : Cell) (U : Set Plane) : Set CellSample :=
  {c | ∀ j < c.1, position z (c.2 j) ∉ U}

private lemma measurable_cellAvoid (z : Cell) {U : Set Plane} (hU : MeasurableSet U) :
    MeasurableSet (cellAvoid z U) := by
  change MeasurableSet {c : CellSample | ∀ j : ℕ, j < c.1 → position z (c.2 j) ∉ U}
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  simp only [imp_iff_not_or]
  exact (measurableSet_lt measurable_const measurable_fst).compl.union
    (((measurable_position z).comp ((measurable_pi_apply j).comp measurable_snd)) hU).compl

private theorem cellAvoid_probability (lam : ℝ≥0) (z : Cell) {U : Set Plane} (hU : MeasurableSet U) :
    cellLaw lam (cellAvoid z U) =
      ENNReal.ofReal (Real.exp (-(lam:ℝ) * (markLaw.real (position z ⁻¹' U)))) := by
  let A := position z ⁻¹' U
  have hm : MeasurableSet A := (measurable_position z) hU
  let t := (markLaw Aᶜ).toNNReal
  have ht : (t : ℝ≥0∞) = markLaw Aᶜ := ENNReal.coe_toNNReal (measure_ne_top _ _)
  rw [cellLaw, Measure.prod_apply (measurable_cellAvoid _ hU)]
  calc
    _ = ∫⁻ n : ℕ, (t:ℝ≥0∞)^n ∂poissonMeasure lam := by
      apply lintegral_congr
      intro n
      change sequenceLaw (Prod.mk n ⁻¹' cellAvoid z U) = _
      have he : Prod.mk n ⁻¹' cellAvoid z U =
          ((Finset.range n : Finset ℕ) : Set ℕ).pi (fun _ => Aᶜ) := by
        ext m
        simp [cellAvoid, A, Set.mem_pi]
      rw [he, ht]
      unfold sequenceLaw
      rw [Measure.infinitePi_pi (fun _ : ℕ => markLaw) (s := Finset.range n) (t := fun _ => Aᶜ)
        (fun _ _ => hm.compl)]
      simp
    _ = _ := by
      rw [Geometry.poisson_probability_generating_function]
      have hh := measureReal_add_measureReal_compl₀ (μ := markLaw) hm.nullMeasurableSet
      have ht' : (t:ℝ) = markLaw.real Aᶜ := rfl
      rw [ht']
      simp only [probReal_univ] at hh
      congr 2
      dsimp [A] at *
      nlinarith

private instance PoissonAvoidance_inst_1 (lam : ℝ≥0) : IsProbabilityMeasure (cellLaw lam) := by
  unfold cellLaw
  infer_instance

theorem finite_window_avoid (lam : ℝ≥0) (S : Finset Cell) {U : Set Plane} (hU : MeasurableSet U) :
    processLaw lam {ω | ∀ z ∈ S, ω z ∈ cellAvoid z U} =
      ENNReal.ofReal (Real.exp (-(lam:ℝ) * ∑ z ∈ S, markLaw.real (position z ⁻¹' U))) := by
  change (Measure.infinitePi (fun _ : Cell => cellLaw lam)) ((S : Set Cell).pi (fun z => cellAvoid z U)) = _
  rw [Measure.infinitePi_pi (fun _ : Cell => cellLaw lam) (s := S) (t := fun z => cellAvoid z U)
    (fun z _ => measurable_cellAvoid z hU)]
  simp_rw [cellAvoid_probability lam _ hU]
  rw [Finset.mul_sum, Real.exp_sum]
  symm
  exact ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)

theorem avoids_probability (lam : ℝ≥0) {U : Set Plane} (hU : MeasurableSet U)
    {N : ℕ} (hN : ∀ x ∈ U, dist 0 x ≤ N) :
    processLaw lam {ω | avoids U ω} = ENNReal.ofReal (Real.exp (-(lam:ℝ)*volume.real U)) := by
  let S := cellBox N
  have hEq : {ω | avoids U ω} = {ω | ∀ z ∈ S, ω z ∈ cellAvoid z U} := by
    ext ω
    constructor
    · intro hd z _ j hj hx
      exact Set.disjoint_left.mp hd ⟨z,j,hj,rfl⟩ hx
    · rintro hall
      apply Set.disjoint_left.mpr
      rintro x ⟨z,j,hj,rfl⟩ hx
      exact hall z (cellBox_of_near N z _ (hN _ hx)) j hj hx
  rw [hEq, finite_window_avoid lam S hU]
  congr 3
  have hcover : U = ⋃ z ∈ S, U ∩ tile z := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hx
      let z : Cell := (⌊x 0⌋,⌊x 1⌋)
      have htile : x ∈ tile z := rfl
      have hc (i : Fin 2) : |x i| ≤ (N:ℝ) := by
        simpa [Real.dist_eq] using (PiLp.dist_apply_le (0:Plane) x i).trans (hN _ hx)
      have hbound (i : Fin 2) : ⌊x i⌋ ∈ Finset.Icc (-(N:ℤ)-1) (N:ℤ) := by
        have hlo := (abs_le.mp (hc i)).1
        have hhi := (abs_le.mp (hc i)).2
        have hl := Int.lt_floor_add_one (x i)
        have hu := Int.floor_le (x i)
        apply Finset.mem_Icc.mpr
        constructor
        · exact_mod_cast (show -(N:ℝ)-1 ≤ (⌊x i⌋:ℝ) by linarith)
        · exact Int.floor_le_floor hhi |>.trans_eq (Int.floor_natCast N)
      exact ⟨z,Finset.mem_product.mpr ⟨hbound 0,hbound 1⟩,hx,htile⟩
    · rintro ⟨z,_,hx,_⟩
      exact hx
  have hp : (S : Set Cell).PairwiseDisjoint (fun z => U ∩ tile z) := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hij (hx.2.symm.trans hy.2)
  have he : volume U = ∑ z ∈ S, markLaw (position z ⁻¹' U) := by
    calc
      volume U = volume (⋃ z ∈ S, U ∩ tile z) := congrArg volume hcover
      _ = _ := by rw [measure_biUnion_finset hp (fun z _ => hU.inter (measurableSet_tile z))]; simp_rw [mark_probability_eq_tile _ hU]
  simpa only [measureReal_def, ENNReal.toReal_sum (fun z _ => measure_ne_top markLaw _)] using congrArg ENNReal.toReal he.symm

end OMA.S_mo_128912.Mecke
end

section
namespace OMA.S_mo_128912

open MeasureTheory Filter TopologicalSpace
open scoped Topology InnerProductSpace unitInterval

private lemma cell_coord_bounds {N k : ℤ} (a : unitInterval)
    (h : |(k : ℝ) + a| ≤ (N : ℝ)) : -N - 1 ≤ k ∧ k ≤ N := by
  obtain ⟨h1,h2⟩ := abs_le.mp h
  constructor
  · exact_mod_cast (show -(N : ℝ) - 1 ≤ (k : ℝ) by linarith [a.2.2])
  · exact_mod_cast (show (k : ℝ) ≤ (N : ℝ) by linarith [a.2.1])

/-- Every sample, including exceptional boundary configurations, is finite in every closed ball. -/
theorem finite_sites_inter_closedBall_zero (ω : Sample) (R : ℝ) :
    (sites ω ∩ Metric.closedBall 0 R).Finite := by
  classical
  obtain ⟨N, hN⟩ := exists_int_ge R
  let coordRange := Finset.Icc (-N-1) N
  let cells := coordRange.product coordRange
  let F : Finset Plane := cells.biUnion fun z =>
    (Finset.range (ω z).1).image (fun j => position z ((ω z).2 j))
  refine F.finite_toSet.subset ?_
  rintro x ⟨⟨z,j,hj,rfl⟩, hR⟩
  have hx : ‖position z ((ω z).2 j)‖ ≤ (N : ℝ) := by
    exact (show ‖position z ((ω z).2 j)‖ ≤ R by simpa [Metric.mem_closedBall] using hR).trans hN
  have h0 := (PiLp.norm_apply_le (position z ((ω z).2 j)) (0 : Fin 2)).trans hx
  have h1 := (PiLp.norm_apply_le (position z ((ω z).2 j)) (1 : Fin 2)).trans hx
  have hI0 : z.1 ∈ coordRange := Finset.mem_Icc.mpr (cell_coord_bounds ((ω z).2 j).1
    (by simpa [position, Real.norm_eq_abs] using h0))
  have hI1 : z.2 ∈ coordRange := Finset.mem_Icc.mpr (cell_coord_bounds ((ω z).2 j).2
    (by simpa [position, Real.norm_eq_abs] using h1))
  exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_product.mpr ⟨hI0,hI1⟩,
    Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩⟩

theorem finite_sites_inter_closedBall (ω : Sample) (c : Plane) (R : ℝ) :
    (sites ω ∩ Metric.closedBall c R).Finite := by
  refine (finite_sites_inter_closedBall_zero ω (R + dist c 0)).subset ?_
  rintro x ⟨hx, hc⟩
  exact ⟨hx, (dist_triangle x c 0).trans (add_le_add (Metric.mem_closedBall.mp hc) le_rfl)⟩

/-- Explicit orthogonal projection onto the equal-distance line of zero and `y` when `y ≠ 0`.
The formula is measurable also at the exceptional input `y = 0`. -/
noncomputable def bisectorPoint (y q : Plane) : Plane :=
  q + ((‖y‖ ^ 2 / 2 - inner ℝ q y) / ‖y‖ ^ 2) • y

private lemma equidist_iff_inner (c y : Plane) :
    dist c 0 = dist c y ↔ inner ℝ c y = ‖y‖ ^ 2 / 2 := by
  rw [← AffineSubspace.mem_perpBisector_iff_dist_eq, AffineSubspace.mem_perpBisector_iff_inner_eq]
  simp

lemma bisectorPoint_dist (y q : Plane) (hy : y ≠ 0) :
    dist (bisectorPoint y q) 0 = dist (bisectorPoint y q) y := by
  rw [equidist_iff_inner, bisectorPoint, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  field_simp [norm_ne_zero_iff.mpr hy]
  ring

lemma bisectorPoint_of_equidist {y c : Plane} (hc : dist c 0 = dist c y) : bisectorPoint y c = c := by
  simp [bisectorPoint, (equidist_iff_inner c y).mp hc]

lemma continuous_bisectorPoint (y : Plane) : Continuous (bisectorPoint y) := by
  unfold bisectorPoint
  fun_prop

lemma measurable_bisectorPoint (y : Sample → Plane) (hy : Measurable y) (q : Plane) :
    Measurable (fun ω => bisectorPoint (y ω) q) := by
  unfold bisectorPoint
  fun_prop

/-- A strict empty-circle witness continues to exclude all competing centers' sites under small
center perturbations. Only finitely many sites affect that local assertion. -/
private lemma eventually_strict_empty {ω : Sample} {c y : Plane}
    (h : ∀ z ∈ sites ω, z ≠ 0 → z ≠ y → dist c 0 < dist c z) :
    ∀ᶠ q in 𝓝 c, ∀ z ∈ sites ω, z ≠ 0 → z ≠ y → dist q 0 < dist q z := by
  let T := sites ω ∩ Metric.closedBall 0 (2 * dist c 0 + 2)
  have ht : T.Finite := finite_sites_inter_closedBall_zero ω _
  have hnear : ∀ᶠ q in 𝓝 c, ∀ z ∈ T, z ≠ 0 → z ≠ y → dist q 0 < dist q z := by
    apply (eventually_all_finite ht).mpr
    intro z hz
    by_cases h0 : z = 0
    · simp [h0]
    by_cases hy : z = y
    · simp [hy]
    have hc : dist c 0 < dist c z := h z hz.1 h0 hy
    have hlt : ∀ᶠ q in 𝓝 c, dist q 0 < dist q z :=
      (isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)).mem_nhds hc
    exact hlt.mono fun _ hq _ _ => hq
  filter_upwards [hnear, Metric.ball_mem_nhds c (show (0:ℝ) < 1 by norm_num)] with q hq hqc
  intro z hz h0 hy
  by_cases hzB : z ∈ Metric.closedBall (0 : Plane) (2 * dist c 0 + 2)
  · exact hq z ⟨hz,hzB⟩ h0 hy
  · have hzfar : 2 * dist c 0 + 2 < dist z 0 := lt_of_not_ge (fun hle => hzB (Metric.mem_closedBall.mpr hle))
    have hqd : dist q c < 1 := Metric.mem_ball.mp hqc
    have hq0 := dist_triangle q c (0 : Plane)
    have hz0 := dist_triangle z q (0 : Plane)
    rw [dist_comm z q] at hz0
    linarith

/-- An exact countable family of tests for the empty-circle criterion on every sampled configuration. -/
theorem delaunayNeighbor_iff_labels (ω : Sample) (y : Plane) :
    DelaunayNeighbor (sites ω) y ↔ (∃ i, labelPoint i ω = y) ∧ y ≠ 0 ∧
      ∃ n : ℕ, ∀ i : VertexLabel, labelPoint i ω = 0 ∨ labelPoint i ω = y ∨
        dist (bisectorPoint y (denseSeq Plane n)) 0 < dist (bisectorPoint y (denseSeq Plane n)) (labelPoint i ω) := by
  classical
  constructor
  · rintro ⟨hy, h0, c, heq, hlt⟩
    refine ⟨(exists_labelPoint_iff ω y).mpr (Set.mem_insert_of_mem _ hy), h0, ?_⟩
    have hc := bisectorPoint_of_equidist heq
    have ht : Tendsto (bisectorPoint y) (𝓝 c) (𝓝 c) := by
      simpa only [hc] using (continuous_bisectorPoint y).tendsto c
    obtain ⟨q, ⟨n,rfl⟩, hq⟩ := (denseRange_denseSeq Plane).inter_nhds_nonempty (ht.eventually (eventually_strict_empty hlt))
    refine ⟨n, fun i => ?_⟩
    by_cases hi : labelPoint i ω = 0
    · exact Or.inl hi
    by_cases hiy : labelPoint i ω = y
    · exact Or.inr (Or.inl hiy)
    have hsite : labelPoint i ω ∈ sites ω := (labelPoint_mem i ω).resolve_left hi
    exact Or.inr (Or.inr (hq _ hsite hi hiy))
  · rintro ⟨hi, hy, n, hn⟩
    have hsite : y ∈ sites ω := ((exists_labelPoint_iff ω y).mp hi).resolve_left hy
    refine ⟨hsite, hy, bisectorPoint y (denseSeq Plane n), bisectorPoint_dist _ _ hy, ?_⟩
    intro z hz h0 hzy
    obtain ⟨i, rfl⟩ := (exists_labelPoint_iff ω z).mpr (Set.mem_insert_of_mem _ hz)
    exact ((hn i).resolve_left h0).resolve_left hzy

theorem measurableSet_delaunayNeighbor (y : Sample → Plane) (hy : Measurable y) :
    MeasurableSet {ω | DelaunayNeighbor (sites ω) (y ω)} := by
  simp only [delaunayNeighbor_iff_labels]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · change MeasurableSet {ω | ∃ i, labelPoint i ω = y ω}
    rw [Set.ofPred_exists]
    exact .iUnion fun i => measurableSet_eq_fun (measurable_labelPoint i) hy
  · exact (measurableSet_eq_fun hy measurable_const).compl
  · change MeasurableSet {ω | ∃ n : ℕ, ∀ i : VertexLabel, labelPoint i ω = 0 ∨ labelPoint i ω = y ω ∨
        dist (bisectorPoint (y ω) (denseSeq Plane n)) 0 < dist (bisectorPoint (y ω) (denseSeq Plane n)) (labelPoint i ω)}
    simp only [Set.ofPred_exists, Set.ofPred_forall]
    refine .iUnion fun n => .iInter fun i => ?_
    have hb := measurable_bisectorPoint y hy (denseSeq Plane n)
    have hi := measurable_labelPoint i
    exact (measurableSet_eq_fun hi measurable_const).union ((measurableSet_eq_fun hi hy).union
      (measurableSet_lt (hb.dist measurable_const) (hb.dist hi)))


end OMA.S_mo_128912
end

section
/-! The locally finite point sets encoded by the marked samples, with the
sigma algebra generated by avoidance tests on bounded Borel regions. -/

namespace OMA.S_mo_128912.ConfigLaw

open Set MeasureTheory MeasureTheory.Measure MeasurableSpace Filter Metric
open scoped ENNReal Topology unitInterval

structure Config where
  points : Set Plane
  finite_window : ∀ c R, (points ∩ closedBall c R).Finite

theorem ext_points {a b : Config} (h : a.points = b.points) : a = b := by cases a; cases b; congr

def miss (U : Set Plane) : Set Config := {s | Disjoint s.points U}
def gen : Set (Set Config) :=
  {A | ∃ U : Set Plane, MeasurableSet U ∧ Bornology.IsBounded U ∧ A = miss U}
instance : MeasurableSpace Config := generateFrom gen

theorem measurableSet_miss {U : Set Plane} (hu : MeasurableSet U) (hb : Bornology.IsBounded U) :
    MeasurableSet (miss U) := measurableSet_generateFrom ⟨U,hu,hb,rfl⟩

theorem isPiSystem_gen : IsPiSystem gen := by
  rintro _ ⟨U,hu,bu,rfl⟩ _ ⟨V,hv,bv,rfl⟩ _
  exact ⟨U ∪ V,hu.union hv,bu.union bv,by ext s; simp [miss,disjoint_union_right]⟩

def ofSample (ω : Sample) : Config := ⟨sites ω, finite_sites_inter_closedBall ω⟩

private theorem measurable_sites_disjoint {U : Set Plane} (hu : MeasurableSet U) :
    MeasurableSet {ω : Sample | Disjoint (sites ω) U} := by
  have he : {ω : Sample | Disjoint (sites ω) U} =
      (⋃ i : Cell × ℕ, {ω | i.2 < (ω i.1).1 ∧ position i.1 ((ω i.1).2 i.2) ∈ U})ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, Set.disjoint_left]
    constructor
    · rintro h ⟨i,hi,hy⟩
      exact h ⟨i.1,i.2,hi,rfl⟩ hy
    · rintro h x ⟨z,j,hj,rfl⟩ hy
      exact h ⟨(z,j),hj,hy⟩
  rw [he]
  apply MeasurableSet.compl
  refine .iUnion fun i => ?_
  have hm : Measurable (fun ω : Sample => (ω i.1).1) := (measurable_pi_apply i.1).fst
  apply (measurableSet_lt (measurable_const (a:=i.2)) hm).inter
  exact ((measurable_position i.1).comp ((measurable_pi_apply i.2).comp (measurable_pi_apply i.1).snd)) hu

theorem measurable_ofSample : Measurable ofSample := by
  apply measurable_generateFrom
  rintro _ ⟨U,hu,_,rfl⟩
  exact measurable_sites_disjoint hu

theorem points_closed (s : Config) : IsClosed s.points := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have h : x ∉ s.points ∩ closedBall x 1 := fun h => hx h.1
  filter_upwards [(s.finite_window x 1).isClosed.isOpen_compl.mem_nhds h,
    Metric.closedBall_mem_nhds x (by norm_num : (0:ℝ)<1)] with y hy hyb
  exact fun hs => hy ⟨hs,hyb⟩

private noncomputable def ballAt (i : ℕ × ℕ) : Set Plane :=
  ball (TopologicalSpace.denseSeq Plane i.1) (1/((i.2:ℝ)+1))

private theorem subset_of_same_avoidance (a b : Config)
    (hs : ∀ i, a ∈ miss (ballAt i) ↔ b ∈ miss (ballAt i)) : a.points ⊆ b.points := by
  intro x hx
  by_contra hn
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp (points_closed b).isOpen_compl x hn
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt (half_pos hε)
  have hr : 0 < 1/((m:ℝ)+1) := by positivity
  obtain ⟨n,hn'⟩ := Metric.denseRange_iff.mp (TopologicalSpace.denseRange_denseSeq Plane) x _ hr
  have hmiss : b ∈ miss (ballAt (n,m)) := by
    apply Set.disjoint_left.mpr
    intro y hy hym
    have hd : dist y (TopologicalSpace.denseSeq Plane n) < 1/((m:ℝ)+1) := hym
    have hxy := dist_triangle y (TopologicalSpace.denseSeq Plane n) x
    rw [dist_comm (TopologicalSpace.denseSeq Plane n) x] at hxy
    exact hsub (show y ∈ ball x ε from by change dist y x < ε; linarith) hy
  exact Set.disjoint_left.mp ((hs _).2 hmiss) hx hn'

instance : CountablySeparated Config := by
  refine ⟨⟨Set.range (fun i => miss (ballAt i)), Set.countable_range _, ?_, ?_⟩⟩
  · rintro _ ⟨i,rfl⟩
    exact measurableSet_miss Metric.isOpen_ball.measurableSet Metric.isBounded_ball
  · intro x _ y _ h
    have hi (i : ℕ × ℕ) : x ∈ miss (ballAt i) ↔ y ∈ miss (ballAt i) :=
      h _ ⟨i,rfl⟩
    exact ext_points (Set.Subset.antisymm (subset_of_same_avoidance _ _ hi)
      (subset_of_same_avoidance _ _ (fun i => (hi i).symm)))

private theorem mark_of_tile {z : Cell} {x : Plane} (hx : x ∈ Mecke.tile z) :
    ∃ u : Mark, position z u = x := by
  obtain ⟨h0,h1,h2,h3⟩ := Mecke.tile_subset_cellSquare z hx
  let u : Mark := (⟨x 0 - z.1,by constructor <;> linarith⟩,⟨x 1 - z.2,by constructor <;> linarith⟩)
  use u
  ext i
  fin_cases i <;> simp [u,position]

private theorem continuous_position (z : Cell) : Continuous (position z) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop

/-- Every locally finite set is realized by a marked sample, irrespective
of null boundary conventions in the sampling law. -/
theorem ofSample_surjective : Function.Surjective ofSample := by
  classical
  intro s
  have hf (z : Cell) : (s.points ∩ Mecke.tile z).Finite := by
    have hh := (isCompact_range (continuous_position z)).isBounded
    obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_closedBall (0:Plane)).mp hh
    exact (s.finite_window 0 r).subset (fun x hx => ⟨hx.1,hr (mark_of_tile hx.2)⟩)
  let V (z : Cell) := (hf z).toFinset
  let e (z : Cell) := Fintype.equivFinOfCardEq (n := (V z).card) (α := ↥(V z)) (by simp)
  have hmem (z : Cell) (x : V z) : x.1 ∈ s.points ∩ Mecke.tile z :=
    (hf z).mem_toFinset.mp x.2
  choose mark hmark using fun z (x : V z) => mark_of_tile (hmem z x).2
  let ω : Sample := fun z => ((V z).card,fun j => if h : j < (V z).card then mark z ((e z).symm ⟨j,h⟩) else 0)
  use ω
  apply ext_points
  ext x
  constructor
  · rintro ⟨z,j,hj,rfl⟩
    change j < (V z).card at hj
    simp only [ω, dif_pos hj, hmark]
    exact (hmem z _).1
  · intro hx
    let z : Cell := (⌊x 0⌋,⌊x 1⌋)
    let v : V z := ⟨x,(hf z).mem_toFinset.mpr ⟨hx,rfl⟩⟩
    let j := e z v
    refine ⟨z,j.val,j.isLt,?_⟩
    simp [ω, j, hmark, v]

end OMA.S_mo_128912.ConfigLaw
end

section
/-! Stationarity of the point sets encoded by the marked independent cells, for
arbitrary real translations.  Local void probabilities determine the law. -/

namespace OMA.S_mo_128912.ConfigLaw

open Set MeasureTheory MeasurableSpace Metric
open scoped ENNReal NNReal Topology unitInterval

def translate (v : Plane) (s : Config) : Config where
  points := (fun x : Plane => x + v) '' s.points
  finite_window c R := by
    apply ((s.finite_window (c-v) R).image (fun x : Plane => x+v)).subset
    rintro y ⟨⟨x,hx,rfl⟩,hd⟩
    refine ⟨x,⟨hx,?_⟩,rfl⟩
    simpa [Metric.mem_closedBall, dist_eq_norm, sub_sub_eq_add_sub, add_sub_assoc,
      sub_add_eq_add_sub, add_comm, add_left_comm, add_assoc] using hd

theorem preimage_miss (v : Plane) (U : Set Plane) :
    translate v ⁻¹' miss U = miss ((fun x : Plane => x+v) ⁻¹' U) := by
  ext s
  change Disjoint ((fun x : Plane => x+v) '' s.points) U ↔ Disjoint s.points _
  exact Set.disjoint_image_left

private theorem bounded_preimage_add (v : Plane) {U : Set Plane} (h : Bornology.IsBounded U) :
    Bornology.IsBounded ((fun x : Plane => x+v) ⁻¹' U) := by
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Plane)).mp h
  refine (Metric.isBounded_iff_subset_closedBall (0 : Plane)).mpr ⟨R + ‖v‖,?_⟩
  intro x hx
  have ha : dist (x+v) 0 ≤ R := hR hx
  have hb := dist_triangle x (x+v) 0
  have hc : dist x (x+v) = ‖v‖ := by simp [dist_eq_norm]
  change dist x 0 ≤ _
  linarith

theorem measurable_translate (v : Plane) : Measurable (translate v) := by
  apply measurable_generateFrom
  rintro _ ⟨U,hu,hb,rfl⟩
  rw [preimage_miss]
  exact measurableSet_miss ((measurable_id.add_const v) hu) (bounded_preimage_add v hb)

theorem avoid_bounded (lam : ℝ≥0) {U : Set Plane} (hu : MeasurableSet U)
    (hb : Bornology.IsBounded U) :
    processLaw lam (ofSample ⁻¹' miss U) = ENNReal.ofReal (Real.exp (-(lam:ℝ) * volume.real U)) := by
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Plane)).mp hb
  obtain ⟨N,hN⟩ := exists_nat_ge R
  apply Mecke.avoids_probability lam hu (N := N)
  intro x hx
  rw [dist_comm]
  exact (hR hx).trans hN

/-- Real translations preserve the full law of the unlabelled sites. -/
theorem translate_law (lam : ℝ≥0) (v : Plane) :
    (processLaw lam).map (translate v ∘ ofSample) = (processLaw lam).map ofSample := by
  have hm := (measurable_translate v).comp measurable_ofSample
  apply MeasureTheory.ext_of_generate_finite gen rfl isPiSystem_gen
  · rintro _ ⟨U,hu,hb,rfl⟩
    rw [Measure.map_apply hm (measurableSet_miss hu hb),
      Measure.map_apply measurable_ofSample (measurableSet_miss hu hb),
      Set.preimage_comp, preimage_miss]
    have hp : MeasurableSet ((fun x : Plane => x+v) ⁻¹' U) := (measurable_id.add_const v) hu
    rw [avoid_bounded lam hp (bounded_preimage_add v hb), avoid_bounded lam hu hb]
    simp only [measureReal_def, measure_preimage_add_right]
  · simp [Measure.map_apply, hm, measurable_ofSample]

theorem measurable_event {E : Set Plane → Prop} (h : MeasurableSet {ω : Sample | E (sites ω)}) :
    MeasurableSet {s : Config | E s.points} := by
  let _ : StandardBorelSpace (Set.Icc (0:ℝ) 1) := measurableSet_Icc.standardBorel
  let _ : StandardBorelSpace Mark := StandardBorelSpace.prod
  let _ : StandardBorelSpace (ℕ → Mark) := inferInstance
  let _ : StandardBorelSpace CellSample := StandardBorelSpace.prod
  let _ : StandardBorelSpace Sample := inferInstanceAs (StandardBorelSpace (Cell → CellSample))
  exact (measurable_ofSample.measurableSet_preimage_iff_of_surjective ofSample_surjective).mp h

theorem measure_translated_sites (lam : ℝ≥0) (v : Plane) {E : Set Plane → Prop}
    (hE : MeasurableSet {ω : Sample | E (sites ω)}) :
    processLaw lam {ω | E ((fun x : Plane => x+v) '' sites ω)} = processLaw lam {ω | E (sites ω)} := by
  let A := {s : Config | E s.points}
  have ha : MeasurableSet A := measurable_event hE
  have he := congrArg (fun μ : Measure Config => μ A) (translate_law lam v)
  change (processLaw lam) ((translate v ∘ ofSample) ⁻¹' A) = (processLaw lam) (ofSample ⁻¹' A)
  simpa only [Measure.map_apply ((measurable_translate v).comp measurable_ofSample) ha,
    Measure.map_apply measurable_ofSample ha] using he

/-- Joint measurability of the translated configuration, including when the
translation is chosen from the same sample. -/
theorem measurable_translate_sample {Ω : Type*} [MeasurableSpace Ω]
    (v : Ω → Plane) (hv : Measurable v) (w : Ω → Sample) (hw : Measurable w) :
    Measurable fun p => translate (v p) (ofSample (w p)) := by
  apply measurable_generateFrom
  rintro _ ⟨U,hu,_,rfl⟩
  let y (i : Cell × ℕ) (p : Ω) := position i.1 ((w p i.1).2 i.2) + v p
  have hset : (fun p => translate (v p) (ofSample (w p))) ⁻¹' miss U =
      (⋃ i : Cell × ℕ, {p | i.2 < (w p i.1).1 ∧ y i p ∈ U})ᶜ := by
    ext p
    change Disjoint ((fun z : Plane => z + v p) '' sites (w p)) U ↔ _
    rw [Set.disjoint_image_left, Set.disjoint_left]
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro h ⟨i,hi,hy⟩
      exact h ⟨i.1,i.2,hi,rfl⟩ hy
    · rintro h z ⟨k,j,hj,rfl⟩ hz
      exact h ⟨(k,j),hj,hz⟩
  rw [hset]
  apply MeasurableSet.compl
  refine .iUnion fun i => ?_
  have hcell := (measurable_pi_apply i.1).comp hw
  have hy : Measurable (y i) := ((measurable_position i.1).comp
    ((measurable_pi_apply i.2).comp hcell.snd)).add hv
  exact (measurableSet_lt (measurable_const (a := i.2)) hcell.fst).inter (hy hu)

end OMA.S_mo_128912.ConfigLaw
end

section
/-! A cluster attached to any unit cell and reaching a specified radial shell
is controlled by an ordinary one-arm probability under the original law. -/
namespace OMA.S_mo_128912.Sprinkling

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal NNReal

def pointGraph (s : Set Plane) : SimpleGraph s where
  Adj x y := x ≠ y ∧ dist (x:Plane) (y:Plane) < 1
  symm := ⟨fun x y h => ⟨h.1.symm,(dist_comm (x:Plane) (y:Plane)) ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable def cellCenter (z : Cell) : Plane := !₂[(z.1:ℝ)+1/2,(z.2:ℝ)+1/2]

theorem dist_center_lt_one {z : Cell} {x : Plane} (hx : x ∈ Mecke.cellSquare z) :
    dist x (cellCenter z) < 1 := by
  obtain ⟨ha,hb,hc,hd⟩ := hx
  have h0 : |x 0 - ((z.1:ℝ)+1/2)| ≤ 1/2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have h1 : |x 1 - ((z.2:ℝ)+1/2)| ≤ 1/2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have he : dist x (cellCenter z)^2 =
      |x 0 - ((z.1:ℝ)+1/2)|^2 + |x 1 - ((z.2:ℝ)+1/2)|^2 := by
    simp [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two,Real.dist_eq,cellCenter]
  have h0' := pow_le_pow_left₀ (abs_nonneg _) h0 2
  have h1' := pow_le_pow_left₀ (abs_nonneg _) h1 2
  nlinarith [dist_nonneg (x := x) (y := cellCenter z)]

theorem oneArm_of_attachment {s : Set Plane} (c : Plane) {r : ℝ} {x y : s}
    (ha : dist x.val c < 1) (hy : r ≤ dist c y.val) (hc : (pointGraph s).Reachable x y) :
    oneArm r ((fun p : Plane => p + -c) '' s) := by
  let t := (fun p : Plane => p + -c) '' s
  let F : pointGraph s →g gilbert t :=
    { toFun := fun a => ⟨a.val + -c,Set.mem_insert_of_mem _ ⟨a.val,a.property,rfl⟩⟩
      map_rel' := by
        rintro a b ⟨hne,hd⟩
        refine ⟨fun e => hne (Subtype.ext ?_),?_⟩
        · exact add_right_cancel (congrArg (fun v : vertices t => v.val) e)
        · simpa using hd }
  let o : vertices t := ⟨0,Set.mem_insert _ _⟩
  have hxo : (gilbert t).Reachable o (F x) := by
    by_cases e : o=F x
    · exact e ▸ SimpleGraph.Reachable.rfl
    · apply SimpleGraph.Adj.reachable (G := gilbert t)
      refine ⟨e,?_⟩
      change dist (0:Plane) (x.val + -c) < 1
      simpa only [dist_zero_left,←sub_eq_add_neg,←dist_eq_norm] using ha
  have hcy := hxo.trans (hc.map F)
  refine ⟨y.val + -c,?_,?_⟩
  · rw [dist_zero_left,←sub_eq_add_neg,←dist_eq_norm,dist_comm]
    exact hy
  · change hops t (F y).val ≠ ⊤
    simp only [hops,dif_pos (F y).property]
    exact SimpleGraph.edist_ne_top_iff_reachable.mpr hcy

/-- One endpoint in a unit cell and another in the shell of radii k±w.
No extra Poisson point is needed to attach the deterministic center to the cell. -/
def shellContact (z : Cell) (k w : ℝ) (s : Set Plane) : Prop :=
  ∃ x y : s, x.val ∈ Mecke.cellSquare z ∧ |dist 0 y.val-k| ≤ w ∧ (pointGraph s).Reachable x y

theorem shellContact_subset (z : Cell) (k w : ℝ) (s : Set Plane) (h : shellContact z k w s) :
    oneArm (|dist 0 (cellCenter z)-k| - w) ((fun p : Plane => p + -(cellCenter z)) '' s) := by
  obtain ⟨x,y,hx,hy,hc⟩ := h
  apply oneArm_of_attachment _ (dist_center_lt_one hx) _ hc
  have hr : |dist 0 (cellCenter z)-dist 0 y.val| ≤ dist (cellCenter z) y.val := by
    simpa only [dist_comm (0:Plane) (cellCenter z),dist_comm (0:Plane) y.val] using
      abs_dist_sub_le (cellCenter z) y.val 0
  have ht := abs_sub_le (dist 0 (cellCenter z)) (dist 0 y.val) k
  linarith

theorem measure_shellContact_le (l : ℝ≥0) (z : Cell) (k w : ℝ) :
    processLaw l {ω | shellContact z k w (sites ω)} ≤
      processLaw l {ω | oneArm (|dist 0 (cellCenter z)-k|-w) (sites ω)} := by
  refine (measure_mono (fun ω h => shellContact_subset z k w (sites ω) h)).trans_eq ?_
  exact ConfigLaw.measure_translated_sites l (-(cellCenter z)) (measurableSet_oneArm _)

end OMA.S_mo_128912.Sprinkling
end

section
/-! Reachability in the unaugmented Poisson configuration and measurable tests
for a component from a cell to a prescribed shell. -/
namespace OMA.S_mo_128912.Sprinkling

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

def pointGraphHom {s t : Set Plane} (h : s ⊆ t) : pointGraph s →g pointGraph t where
  toFun := fun a => ⟨a.val,h a.property⟩
  map_rel' := fun hadj => ⟨fun he => hadj.1 (Subtype.ext (congrArg (fun a : t => a.val) he)), hadj.2⟩

theorem shellContact_mono {s t : Set Plane} (hs : s ⊆ t) (z : Cell) (k w : ℝ) :
    shellContact z k w s → shellContact z k w t := by
  rintro ⟨x,y,hx,hy,hc⟩
  exact ⟨⟨x.val,hs x.property⟩,⟨y.val,hs y.property⟩,hx,hy,hc.map (pointGraphHom hs)⟩

def labelSite (i : Cell × ℕ) (ω : Sample) : Plane := position i.1 ((ω i.1).2 i.2)

def activeLabel (i : Cell × ℕ) (ω : Sample) : Prop := i.2 < (ω i.1).1

theorem labelSite_mem {ω : Sample} {i : Cell × ℕ} (h : activeLabel i ω) : labelSite i ω ∈ sites ω :=
  ⟨i.1,i.2,h,rfl⟩

theorem measurable_labelSite (i : Cell × ℕ) : Measurable (labelSite i) :=
  (measurable_position i.1).comp ((measurable_pi_apply i.2).comp (measurable_pi_apply i.1).snd)

theorem measurableSet_activeLabel (i : Cell × ℕ) : MeasurableSet {ω | activeLabel i ω} :=
  measurableSet_lt measurable_const (measurable_pi_apply i.1).fst

def links (ω : Sample) : ℕ → Plane → Plane → Prop
  | 0,x,y => x=y
  | n+1,x,y => ∃ i, activeLabel i ω ∧ dist x (labelSite i ω) < 1 ∧ links ω n (labelSite i ω) y

theorem measurableSet_links {Ω : Type*} [MeasurableSpace Ω] (w : Ω → Sample) (hw : Measurable w)
    (n : ℕ) (x y : Ω → Plane) (hx : Measurable x) (hy : Measurable y) :
    MeasurableSet {a | links (w a) n (x a) (y a)} := by
  induction n generalizing x with
  | zero => exact measurableSet_eq_fun hx hy
  | succ n ih =>
    change MeasurableSet {a | ∃ i, activeLabel i (w a) ∧ dist (x a) (labelSite i (w a)) < 1 ∧
      links (w a) n (labelSite i (w a)) (y a)}
    simp only [Set.ofPred_exists]
    refine .iUnion fun i => ((measurableSet_activeLabel i).preimage hw).inter ?_
    have hi := (measurable_labelSite i).comp hw
    exact (measurableSet_lt (hx.dist hi) measurable_const).inter (ih _ hi)

private theorem links_of_walk {ω : Sample} {u v : sites ω} (w : (pointGraph (sites ω)).Walk u v) :
    links ω w.length u.val v.val := by
  induction w with
  | nil => rfl
  | @cons a b c hab w ih =>
    obtain ⟨z,j,hj,hx⟩ := b.property
    refine ⟨(z,j),hj,?_,?_⟩
    · simpa [labelSite,←hx] using hab.2
    · simpa [labelSite,←hx] using ih

private theorem reach_of_links {ω : Sample} (n : ℕ) {u v : sites ω} (h : links ω n u.val v.val) :
    (pointGraph (sites ω)).Reachable u v := by
  induction n generalizing u with
  | zero => exact (Subtype.ext h : u=v) ▸ SimpleGraph.Reachable.rfl
  | succ n ih =>
    obtain ⟨i,hi,hd,hl⟩ := h
    let a : sites ω := ⟨labelSite i ω,labelSite_mem hi⟩
    have ha := ih (u := a) hl
    by_cases he : u=a
    · exact he ▸ ha
    · exact (show (pointGraph (sites ω)).Adj u a from ⟨he,hd⟩).reachable.trans ha

theorem measurableSet_shellContact (z : Cell) (k w : ℝ) :
    MeasurableSet {ω : Sample | shellContact z k w (sites ω)} := by
  have h (ω : Sample) : shellContact z k w (sites ω) ↔
      ∃ (i j : Cell × ℕ) (n : ℕ), activeLabel i ω ∧ activeLabel j ω ∧
        labelSite i ω ∈ Mecke.cellSquare z ∧ |dist 0 (labelSite j ω)-k| ≤ w ∧
        links ω n (labelSite i ω) (labelSite j ω) := by
    constructor
    · rintro ⟨x,y,hx,hy,⟨p⟩⟩
      obtain ⟨i,m,hm,hpos⟩ := x.property
      obtain ⟨j,n,hn,hpos'⟩ := y.property
      refine ⟨(i,m),(j,n),p.length,hm,hn,?_,?_,?_⟩
      · simpa [labelSite,←hpos] using hx
      · simpa [labelSite,←hpos'] using hy
      · simpa [labelSite,←hpos,←hpos'] using links_of_walk p
    · rintro ⟨i,j,n,hi,hj,hx,hy,hc⟩
      exact ⟨⟨_,labelSite_mem hi⟩,⟨_,labelSite_mem hj⟩,hx,hy,reach_of_links n hc⟩
  simp only [h,Set.ofPred_exists]
  refine .iUnion fun i => .iUnion fun j => .iUnion fun n => (measurableSet_activeLabel i).inter
    ((measurableSet_activeLabel j).inter (((measurable_labelSite i) (Mecke.measurableSet_cellSquare z)).inter ?_))
  exact (measurableSet_le ((measurable_const.dist (measurable_labelSite j)).sub_const k).abs measurable_const).inter
    (measurableSet_links id measurable_id n _ _ (measurable_labelSite i) (measurable_labelSite j))

/-- From the augmented origin one enters a component of genuine points through
one point at distance strictly less than one. -/
def rawAttached (s : Set Plane) (b : Plane) : Prop :=
  ∃ (x y : s), y.val=b ∧ dist 0 x.val < 1 ∧ (pointGraph s).Reachable x y

private theorem rawAttached_step {s : Set Plane} {a b : vertices s} (h : (gilbert s).Adj a b)
    (ha : a.val=0 ∨ rawAttached s a.val) : b.val=0 ∨ rawAttached s b.val := by
  by_cases hb : b.val=0
  · exact Or.inl hb
  have hb' : b.val∈s := (Set.mem_insert_iff.mp b.property).resolve_left hb
  right
  rcases ha with h0|⟨x,y,hy,hx,hc⟩
  · exact ⟨⟨_,hb'⟩,⟨_,hb'⟩,rfl,h0 ▸ h.2,SimpleGraph.Reachable.rfl⟩
  · have he : (pointGraph s).Adj y ⟨b.val,hb'⟩ := by
      refine ⟨fun he => h.1 (Subtype.ext ?_),?_⟩
      · exact hy.symm.trans (congrArg (fun r : s => r.val) he)
      · simpa [hy] using h.2
    exact ⟨x,⟨_,hb'⟩,rfl,hx,hc.trans he.reachable⟩

private theorem rawAttached_walk {s : Set Plane} {a b : vertices s} (w : (gilbert s).Walk a b)
    (ha : a.val=0 ∨ rawAttached s a.val) : b.val=0 ∨ rawAttached s b.val := by
  induction w with
  | nil => exact ha
  | cons h w ih => exact ih (rawAttached_step h ha)

theorem rawAttached_of_oneArm {r : ℝ} (hr : 0 < r) {s : Set Plane} (h : oneArm r s) :
    ∃ b, r ≤ dist 0 b ∧ rawAttached s b := by
  obtain ⟨b,hb,hc⟩ := h
  have hv : b ∈ vertices s := by by_contra hv; simp [hops,hv] at hc
  have hrb : b ≠ 0 := by intro H; simp [H] at hb; linarith
  have hreach : (gilbert s).Reachable ⟨0,Set.mem_insert _ _⟩ ⟨b,hv⟩ :=
    SimpleGraph.reachable_of_edist_ne_top (by simpa [hops,hv] using hc)
  obtain ⟨p⟩ := hreach
  exact ⟨b,hb,(rawAttached_walk p (Or.inl rfl)).resolve_left hrb⟩

end OMA.S_mo_128912.Sprinkling
end

section
/-! Control the influence of resampling one entire Poisson cell by its
add-one pivotal probability. The event may depend on the whole configuration. -/
namespace OMA.S_mo_128912.Sprinkling

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

private instance CellInfluence_inst_1 (l : ℝ≥0) : IsProbabilityMeasure (cellLaw l) := by unfold cellLaw; infer_instance

noncomputable def influenceConstant (l : ℝ≥0) : ℝ≥0∞ := ENNReal.ofReal ((l:ℝ)*Real.exp l)

theorem poisson_tail_to_atom (l : ℝ≥0) (j : ℕ) :
    poissonMeasure l (Ioi j) ≤ influenceConstant l * poissonMeasure l {j} := by
  have hset : Ioi j = ⋃ k : ℕ, ({j+k+1} : Set ℕ) := by
    ext n
    simp only [mem_Ioi,mem_iUnion,mem_singleton_iff]
    constructor
    · exact fun h => ⟨n-j-1,by omega⟩
    · rintro ⟨k,rfl⟩
      omega
  have hatom (k : ℕ) : poissonMeasure l {j+k+1} ≤
      (influenceConstant l * poissonMeasure l {j}) * poissonMeasure l {k} := by
    simp only [poissonMeasure_singleton,influenceConstant]
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hf0 := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add j k)
    have hf : (j.factorial:ℝ)*k.factorial ≤ ((j+k+1).factorial:ℝ) := by
      exact_mod_cast hf0.trans (Nat.factorial_le (Nat.le_succ _))
    rw [pow_succ,pow_add]
    calc
      _ ≤ Real.exp (-(l:ℝ))*((l:ℝ)^j*l^k*l)/(j.factorial*k.factorial) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hf
      _ = _ := by rw [Real.exp_neg]; field_simp
  have hall : (⋃ k : ℕ, ({k} : Set ℕ)) = univ := by ext; simp
  have hsum : (∑' k : ℕ, poissonMeasure l {k}) = 1 := by
    rw [← measure_iUnion (fun i j h => disjoint_singleton.mpr h) (fun i : ℕ => measurableSet_singleton i),
      hall,measure_univ]
  rw [hset]
  exact (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum hatom).trans_eq (by rw [ENNReal.tsum_mul_left,hsum,mul_one]))

private theorem count_crossing {Ω : Type*} [MeasurableSpace Ω] (l : ℝ≥0) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (D : ℕ → Set Ω) (hD : ∀ n, MeasurableSet (D n)) :
    ((poissonMeasure l).prod μ) {p | p.2 ∈ D p.1 ∧ p.2 ∉ D 0} ≤
      influenceConstant l * ((poissonMeasure l).prod μ) {p | p.2 ∈ D (p.1+1) ∧ p.2 ∉ D p.1} := by
  let B := fun j => D (j+1) \ D j
  let P := (poissonMeasure l).prod μ
  have hB j : MeasurableSet (B j) := (hD _).diff (hD _)
  have hex (n : ℕ) (x : Ω) (hx : x ∈ D n) (h0 : x ∉ D 0) : ∃ j<n, x ∈ B j := by
    induction n with
    | zero => exact (h0 hx).elim
    | succ n ih =>
      by_cases h : x ∈ D n
      · obtain ⟨j,hj,hjj⟩ := ih h
        exact ⟨j,hj.trans (Nat.lt_succ_self n),hjj⟩
      · exact ⟨n,Nat.lt_succ_self _,hx,h⟩
  have hp : {p : ℕ × Ω | p.2 ∈ D (p.1+1) ∧ p.2 ∉ D p.1} = ⋃ j : ℕ, ({j}:Set ℕ) ×ˢ B j := by
    ext p
    simp [B]
  have hd : Pairwise (fun i j : ℕ => Disjoint (({i}:Set ℕ) ×ˢ B i) (({j}:Set ℕ) ×ˢ B j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr (fun p hi hj => hij (hi.1.symm.trans hj.1))
  calc
    _ ≤ P (⋃ j : ℕ, Ioi j ×ˢ B j) := by
      apply measure_mono
      rintro ⟨n,x⟩ ⟨hx,h0⟩
      obtain ⟨j,hj,hb⟩ := hex n x hx h0
      exact mem_iUnion.mpr ⟨j,hj,hb⟩
    _ ≤ ∑' j : ℕ, P (Ioi j ×ˢ B j) := measure_iUnion_le _
    _ ≤ ∑' j : ℕ, influenceConstant l * P (({j}:Set ℕ) ×ˢ B j) := by
      apply ENNReal.tsum_le_tsum
      intro j
      change ((poissonMeasure l).prod μ) _ ≤ _ * ((poissonMeasure l).prod μ) _
      rw [Measure.prod_prod,Measure.prod_prod,← mul_assoc]
      exact mul_le_mul_left (α := ℝ≥0∞) (poisson_tail_to_atom l j) _
    _ = _ := by rw [ENNReal.tsum_mul_left,hp,measure_iUnion hd (fun j => (measurableSet_singleton j).prod (hB j))]

def clearCell (z : Cell) (ω : Sample) : Sample := Function.update ω z (0,(ω z).2)

theorem measurable_clearCell (z : Cell) : Measurable (clearCell z) := by
  unfold clearCell
  fun_prop

def gainedInCell (E : Set Plane → Prop) (z : Cell) : Set Sample :=
  {ω | E (sites ω) ∧ ¬ E (sites (clearCell z ω))}

private theorem gained_fixed_bound (l : ℝ≥0) (z : Cell) (E : Set Plane → Prop)
    (hm : MeasurableSet {ω : Sample | E (sites ω)}) (ω : Sample) :
    cellLaw l {q | Function.update ω z q ∈ gainedInCell E z} ≤
      influenceConstant l * cellLaw l {q | Function.update ω z q ∈ pivotal E z} := by
  let D := fun (n : ℕ) => {m : ℕ → Mark | E (Mecke.configuration ω z n m)}
  have mD n : MeasurableSet (D n) := hm.preimage (show Measurable (fun m : ℕ → Mark =>
    Function.update ω z (n,m)) by fun_prop)
  have h := count_crossing l Mecke.sequenceLaw D mD
  convert! h using 2
  · ext q
    simp [gainedInCell,clearCell,Mecke.configuration,D]
  · congr 1
    ext q
    simp [pivotal,raiseOne,Mecke.configuration,D]

theorem measure_gainedInCell_le (l : ℝ≥0) (z : Cell) (E : Set Plane → Prop)
    (hm : MeasurableSet {ω : Sample | E (sites ω)}) :
    processLaw l (gainedInCell E z) ≤ influenceConstant l * processLaw l (pivotal E z) := by
  have hg : MeasurableSet (gainedInCell E z) := hm.inter (hm.preimage (measurable_clearCell z)).compl
  have hres (T : Set Sample) (hT : MeasurableSet T) :
      processLaw l T = ∫⁻ ω, cellLaw l {q | Function.update ω z q ∈ T} ∂processLaw l := by
    have hu : MeasurePreserving (fun p : Sample × CellSample => Function.update p.1 z p.2)
      ((processLaw l).prod (cellLaw l)) (processLaw l) := Mecke.resample_preserving (cellLaw l) z
    rw [← hu.measure_preimage hT.nullMeasurableSet,
      Measure.prod_apply (hT.preimage (measurable_update' (a := z)))]
    rfl
  rw [hres _ hg,hres _ (measurableSet_pivotal hm z),← lintegral_const_mul' _ _
    (show influenceConstant l ≠ ⊤ from ENNReal.ofReal_ne_top)]
  exact lintegral_mono (gained_fixed_bound l z E hm)

private theorem sites_clear_subset (z : Cell) (ω : Sample) : sites (clearCell z ω) ⊆ sites ω := by
  rintro x ⟨i,j,hj,hx⟩
  by_cases hi : i=z
  · subst i
    simp [clearCell] at hj
  · exact ⟨i,j,by simpa [clearCell,Function.update_of_ne hi] using hj,
      by simpa [clearCell,Function.update_of_ne hi] using hx⟩

private theorem sites_clear_update (z : Cell) (ω : Sample) (q : CellSample) :
    sites (clearCell z (Function.update ω z q)) = sites (clearCell z ω) := by
  ext x
  change x ∈ Mecke.configuration (Function.update ω z q) z 0 _ ↔ x ∈ Mecke.configuration ω z 0 _
  simp only [Mecke.mem_configuration,not_lt_zero,false_and,exists_const, false_or]
  constructor <;> rintro ⟨a,ha,j,hj,hx⟩ <;> exact ⟨a,ha,j,by simpa [Function.update_of_ne ha] using hj,
    by simpa [Function.update_of_ne ha] using hx⟩

/-- Resampling influence of a whole cell is at most 2 λ exp(λ) times the probability
of an actual pivotal next mark in that cell, uniformly in the event and the cell. -/
theorem cell_resampling_influence_le (l : ℝ≥0) (z : Cell) (E : Set Plane → Prop)
    (hm : MeasurableSet {ω : Sample | E (sites ω)})
    (hinc : ∀ s t : Set Plane, s ⊆ t → E s → E t) :
    ((processLaw l).prod (cellLaw l)) {p | E (sites p.1) ≠ E (sites (Function.update p.1 z p.2))} ≤
      2*influenceConstant l * processLaw l (pivotal E z) := by
  let T := gainedInCell E z
  let up := fun p : Sample × CellSample => Function.update p.1 z p.2
  have hT : MeasurableSet T := hm.inter (hm.preimage (measurable_clearCell z)).compl
  have hf : MeasurePreserving (Prod.fst : Sample × CellSample → Sample)
      ((processLaw l).prod (cellLaw l)) (processLaw l) := measurePreserving_fst
  have hcov : {p : Sample × CellSample | E (sites p.1) ≠ E (sites (up p))} ⊆
      (Prod.fst ⁻¹' T) ∪ (up ⁻¹' T) := by
    intro p hp
    have he : sites (clearCell z (up p)) = sites (clearCell z p.1) := sites_clear_update _ _ _
    have h0 : ¬ E (sites (clearCell z p.1)) := by
      intro h
      exact hp (propext ⟨fun _ => hinc _ _ (sites_clear_subset z (up p)) (he ▸ h),
        fun _ => hinc _ _ (sites_clear_subset z p.1) h⟩)
    by_cases h : E (sites p.1)
    · exact Or.inl ⟨h,h0⟩
    have h' : E (sites (up p)) := by by_contra hn; exact hp (propext (iff_of_false h hn))
    exact Or.inr ⟨h',he ▸ h0⟩
  refine (measure_mono hcov).trans ((measure_union_le _ _).trans ?_)
  have hup : MeasurePreserving up ((processLaw l).prod (cellLaw l)) (processLaw l) :=
    Mecke.resample_preserving (cellLaw l) z
  rw [hf.measure_preimage hT.nullMeasurableSet, hup.measure_preimage hT.nullMeasurableSet]
  have hp := measure_gainedInCell_le l z E hm
  change processLaw l (gainedInCell E z) + _ ≤ _
  exact (add_le_add hp hp).trans_eq (by ring)

end OMA.S_mo_128912.Sprinkling
end

section
/-! Finite-coordinate hybrid couplings for revealing independent Poisson cells. -/
namespace OMA.S_mo_128912.Sprinkling

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

private instance AdaptiveSwap_inst_1 (l : ℝ≥0) : IsProbabilityMeasure (cellLaw l) := by unfold cellLaw; infer_instance

def mix (S : Finset Cell) (x y : Sample) : Sample := fun i => if i ∈ S then y i else x i

def swapCells (S : Finset Cell) (p : Sample × Sample) : Sample × Sample :=
  (mix S p.1 p.2,mix S p.2 p.1)

theorem measurable_mix (S : Finset Cell) : Measurable (fun p : Sample × Sample => mix S p.1 p.2) := by
  apply measurable_pi_lambda
  intro i
  by_cases h : i ∈ S
  · simp only [mix,if_pos h]
    fun_prop
  · simp only [mix,if_neg h]
    fun_prop

/-- Swapping an arbitrary prespecified finite set of cells between independent
copies of the original process preserves their joint law. -/
theorem swapCells_preserving (l : ℝ≥0) (S : Finset Cell) :
    MeasurePreserving (swapCells S) ((processLaw l).prod (processLaw l))
      ((processLaw l).prod (processLaw l)) := by
  let Z := fun p : Sample × Sample => fun i => (p.1 i,p.2 i)
  let unzip := fun w : Cell → CellSample × CellSample => (fun i => (w i).1,fun i => (w i).2)
  let law := Measure.infinitePi (fun _ : Cell => (cellLaw l).prod (cellLaw l))
  let P := (processLaw l).prod (processLaw l)
  have hz : MeasurePreserving Z P law := zip_preserving (cellLaw l) (cellLaw l)
  have mu : Measurable unzip := by dsimp [unzip]; fun_prop
  have hu : MeasurePreserving unzip law P := by
    refine ⟨mu,?_⟩
    rw [← hz.map_eq,Measure.map_map mu hz.measurable]
    exact Measure.map_id
  let flip := fun (i : Cell) (p : CellSample × CellSample) => if i ∈ S then p.swap else p
  have hi (i : Cell) : MeasurePreserving (flip i) ((cellLaw l).prod (cellLaw l))
      ((cellLaw l).prod (cellLaw l)) := by
    by_cases h : i ∈ S
    · simpa [flip,h] using (Measure.measurePreserving_swap (μ := cellLaw l) (ν := cellLaw l))
    · simp only [flip,if_neg h]
      exact MeasurePreserving.id _
  have hflip : MeasurePreserving (fun w : Cell → CellSample × CellSample => fun i => flip i (w i)) law law := by
    refine ⟨measurable_pi_lambda _ (fun i => (hi i).measurable.comp (measurable_pi_apply i)),?_⟩
    dsimp only [law]
    rw [Measure.infinitePi_map_pi _ (fun i => (hi i).measurable)]
    exact congrArg Measure.infinitePi (funext fun i => (hi i).map_eq)
  convert! hu.comp (hflip.comp hz) using 1
  funext p
  apply Prod.ext <;> funext i <;> by_cases h : i ∈ S <;> simp [swapCells,mix,unzip,Z,flip,h]

def flipAt (E : Set Sample) (z : Cell) : Set (Sample × CellSample) :=
  {p | (p.1 ∈ E) ≠ (Function.update p.1 z p.2 ∈ E)}

private theorem measurableSet_unequal {Ω : Type*} [MeasurableSpace Ω] {A B : Set Ω}
    (ha : MeasurableSet A) (hb : MeasurableSet B) :
    MeasurableSet {x | (x ∈ A) ≠ (x ∈ B)} := by
  have he : {x | (x ∈ A) ≠ (x ∈ B)} = (A \ B) ∪ (B \ A) := by
    ext x
    change ((x ∈ A) ≠ (x ∈ B)) ↔ (x ∈ A ∧ x ∉ B) ∨ (x ∈ B ∧ x ∉ A)
    by_cases h : x ∈ A <;> by_cases h' : x ∈ B <;> simp [h,h']
  rw [he]
  exact (ha.diff hb).union (hb.diff ha)

theorem measurableSet_flipAt {E : Set Sample} (hE : MeasurableSet E) (z : Cell) :
    MeasurableSet (flipAt E z) := measurableSet_unequal (hE.preimage measurable_fst)
      (hE.preimage (measurable_update' (a := z)))

private theorem measure_separate_query (l : ℝ≥0) (S : Finset Cell) (z : Cell) (hz : z ∉ S)
    (A E : Set Sample) (hA : MeasurableSet A) (hE : MeasurableSet E)
    (hdep : DependsOn (fun x : Sample => x ∈ A) (S : Set Cell)) :
    ((processLaw l).prod (processLaw l))
      {p | p.2 ∈ A ∧ (p.1,p.2 z) ∈ flipAt E z} =
      processLaw l A * ((processLaw l).prod (cellLaw l)) (flipAt E z) := by
  let P := processLaw l
  let Q := cellLaw l
  let T := flipAt E z
  let F := fun p : Sample × (Sample × CellSample) => (p.1,Function.update p.2.1 z p.2.2)
  have hu : MeasurePreserving (fun p : Sample × CellSample => Function.update p.1 z p.2)
      (P.prod Q) P := Mecke.resample_preserving Q z
  have hF : MeasurePreserving F (P.prod (P.prod Q)) (P.prod P) := (MeasurePreserving.id P).prod hu
  have hT : MeasurableSet T := measurableSet_flipAt hE z
  have hD : MeasurableSet {p : Sample × Sample | p.2 ∈ A ∧ (p.1,p.2 z) ∈ T} :=
    (hA.preimage measurable_snd).inter (hT.preimage (by fun_prop))
  have he : F ⁻¹' {p : Sample × Sample | p.2 ∈ A ∧ (p.1,p.2 z) ∈ T} =
      {p : Sample × (Sample × CellSample) | p.2.1 ∈ A ∧ (p.1,p.2.2) ∈ T} := by
    ext p
    change (Function.update p.2.1 z p.2.2 ∈ A ∧ (p.1,Function.update p.2.1 z p.2.2 z) ∈ T) ↔ _
    have h : (Function.update p.2.1 z p.2.2 ∈ A) = (p.2.1 ∈ A) :=
      hdep (fun i (hi : i ∈ S) => Function.update_of_ne (show i ≠ z from fun e => hz (e ▸ hi)) _ _)
    simp [h]
  have hprod : MeasurableSet {p : Sample × (Sample × CellSample) | p.2.1 ∈ A ∧ (p.1,p.2.2) ∈ T} :=
    (hA.preimage (measurable_fst.comp measurable_snd)).inter (hT.preimage (by fun_prop))
  change (P.prod P) _ = P A * (P.prod Q) T
  rw [← hF.measure_preimage hD.nullMeasurableSet,he,Measure.prod_apply hprod,
    Measure.prod_apply hT,← lintegral_const_mul' _ _ (measure_ne_top P A)]
  apply lintegral_congr
  intro x
  exact Measure.prod_prod A ((fun q => (x,q)) ⁻¹' T)

/-- At a search prefix decided by S, the probability that the next untouched
coordinate changes the hybrid's output factors precisely into prefix probability
times the original unconditional resampling influence. -/
theorem hybrid_query_factor (l : ℝ≥0) (S : Finset Cell) (z : Cell) (hz : z ∉ S)
    (A E : Set Sample) (hA : MeasurableSet A) (hE : MeasurableSet E)
    (hdep : DependsOn (fun x : Sample => x ∈ A) (S : Set Cell)) :
    ((processLaw l).prod (processLaw l)) {p | p.1 ∈ A ∧
      (mix S p.1 p.2 ∈ E) ≠ (mix (insert z S) p.1 p.2 ∈ E)} =
      processLaw l A * ((processLaw l).prod (cellLaw l)) (flipAt E z) := by
  let T := {p : Sample × Sample | p.2 ∈ A ∧ (p.1,p.2 z) ∈ flipAt E z}
  have hT : MeasurableSet T := (hA.preimage measurable_snd).inter
    ((measurableSet_flipAt hE z).preimage (by fun_prop))
  have he : {p : Sample × Sample | p.1 ∈ A ∧
      (mix S p.1 p.2 ∈ E) ≠ (mix (insert z S) p.1 p.2 ∈ E)} = swapCells S ⁻¹' T := by
    ext p
    have h : (mix S p.2 p.1 ∈ A) = (p.1 ∈ A) := hdep (fun i (hi : i ∈ S) => by simp [mix,hi])
    have hmix : mix (insert z S) p.1 p.2 = Function.update (mix S p.1 p.2) z (mix S p.2 p.1 z) := by
      funext i
      by_cases hi : i=z
      · subst i; simp [mix,hz]
      · simp [mix,hi]
    change _ ↔ (mix S p.2 p.1 ∈ A ∧ (mix S p.1 p.2 ∈ E) ≠
      (Function.update (mix S p.1 p.2) z (mix S p.2 p.1 z) ∈ E))
    rw [h,←hmix]
    rfl
  rw [he,(swapCells_preserving l S).measure_preimage hT.nullMeasurableSet]
  exact measure_separate_query l S z hz A E hA hE hdep

end OMA.S_mo_128912.Sprinkling
end

section
/-! OSSS for adaptive, almost-surely finite lists of queries to independent
Poisson cells. Each successful terminal transcript certifies the event. -/
namespace OMA.S_mo_128912.Sprinkling

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

private instance PoissonOSSS_inst_1 (l : ℝ≥0) : IsProbabilityMeasure (cellLaw l) := by unfold cellLaw; infer_instance

def queryPrefix (read : Sample → List Cell) (L : List Cell) (z : Cell) : Set Sample :=
  {ω | (L ++ [z]).IsPrefix (read ω)}

def successfulLeaf (read : Sample → List Cell) (E : Set Sample) (L : List Cell) : Set Sample :=
  {ω | read ω = L ∧ ω ∈ E}

private theorem first_hybrid_change (L : List Cell) (x y : Sample) (E : Set Sample)
    (hx : x ∈ E) (hlast : mix L.toFinset x y ∉ E) :
    ∃ M z, (M ++ [z]).IsPrefix L ∧
      (mix M.toFinset x y ∈ E) ≠ (mix (insert z M.toFinset) x y ∈ E) := by
  induction L using List.reverseRecOn with
  | nil =>
    have h0 : mix ∅ x y = x := by funext i; simp [mix]
    exact (hlast (by simpa only [List.toFinset_nil,h0] using hx)).elim
  | append_singleton L z ih =>
    by_cases h : mix L.toFinset x y ∈ E
    · refine ⟨L,z,⟨[],by simp⟩,?_⟩
      have he : (L++[z]).toFinset = insert z L.toFinset := by ext; simp
      rw [he] at hlast
      exact fun eq => hlast (eq ▸ h)
    · obtain ⟨M,v,hpre,hflip⟩ := ih h
      exact ⟨M,v,hpre.trans (show L.IsPrefix (L++[z]) from ⟨[z],rfl⟩),hflip⟩

private theorem hybrid_leaf_factor (l : ℝ≥0) (S : Finset Cell) (A B : Set Sample)
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hdep : DependsOn (fun x : Sample => x ∈ A) (S : Set Cell)) :
    ((processLaw l).prod (processLaw l)) {p | p.1 ∈ A ∧ mix S p.1 p.2 ∈ B} =
      processLaw l A * processLaw l B := by
  have he : {p : Sample × Sample | p.1 ∈ A ∧ mix S p.1 p.2 ∈ B} = swapCells S ⁻¹' (B ×ˢ A) := by
    ext p
    have ha : (mix S p.2 p.1 ∈ A) = (p.1 ∈ A) := hdep (fun i (hi : i ∈ S) => by simp [mix,hi])
    change _ ↔ mix S p.1 p.2 ∈ B ∧ mix S p.2 p.1 ∈ A
    rw [ha]
    exact and_comm
  rw [he,(swapCells_preserving l S).measure_preimage (hB.prod hA).nullMeasurableSet,
    Measure.prod_prod,mul_comm]

/-- The factor counting queries is the sum of their prefix probabilities.
It equals ordinary revealment when an algorithm reads each cell at most once.
Only causality of the next query and correctness of the successful leaf are required. -/
theorem osss_poisson_cells (l : ℝ≥0) (E : Set Sample) (hE : MeasurableSet E)
    (read : Sample → List Cell)
    (hmLeaf : ∀ L, MeasurableSet (successfulLeaf read E L))
    (hlocLeaf : ∀ L, DependsOn (fun x : Sample => x ∈ successfulLeaf read E L) (L.toFinset : Set Cell))
    (hmQuery : ∀ L z, MeasurableSet (queryPrefix read L z))
    (hlocQuery : ∀ L z, DependsOn (fun x : Sample => x ∈ queryPrefix read L z) (L.toFinset : Set Cell)) :
    processLaw l E * processLaw l Eᶜ ≤ ∑' z : Cell,
      (∑' L : List Cell, processLaw l (queryPrefix read L z)) *
        ((processLaw l).prod (cellLaw l)) (flipAt E z) := by
  let P := processLaw l
  let D := P.prod P
  let A := fun L : List Cell => successfulLeaf read E L
  let B := fun L : List Cell => {p : Sample × Sample | p.1 ∈ A L ∧ mix L.toFinset p.1 p.2 ∈ Eᶜ}
  let Q := fun L z => queryPrefix read L z
  let T := fun (z : Cell) (L : List Cell) => {p : Sample × Sample | p.1 ∈ Q L z ∧
    (mix L.toFinset p.1 p.2 ∈ E) ≠ (mix (insert z L.toFinset) p.1 p.2 ∈ E)}
  have hB (L) : MeasurableSet (B L) := ((hmLeaf L).preimage measurable_fst).inter
    (hE.compl.preimage (measurable_mix L.toFinset))
  have hdA : Pairwise (fun L M => Disjoint (A L) (A M)) := by
    intro L M h
    exact Set.disjoint_left.mpr (fun x hx hy => h (hx.1.symm.trans hy.1))
  have hdB : Pairwise (fun L M => Disjoint (B L) (B M)) := by
    intro L M h
    exact Set.disjoint_left.mpr (fun x hx hy => (Set.disjoint_left.mp (hdA h)) hx.1 hy.1)
  have he : E = ⋃ L, A L := by
    ext x
    exact ⟨fun h => mem_iUnion.mpr ⟨read x,rfl,h⟩,fun h => (mem_iUnion.mp h).elim (fun _ hh => hh.2)⟩
  have hhit : (⋃ L, B L) ⊆ ⋃ z, ⋃ L, T z L := by
    intro p h
    obtain ⟨L,⟨hL,he⟩,hno⟩ := mem_iUnion.mp h
    obtain ⟨M,z,hpre,hf⟩ := first_hybrid_change L p.1 p.2 E he hno
    have hq : p.1 ∈ Q M z := by change (M++[z]).IsPrefix (read p.1); rwa [hL]
    exact mem_iUnion.mpr ⟨z,mem_iUnion.mpr ⟨M,hq,hf⟩⟩
  have hT (z : Cell) (L : List Cell) :
      D (T z L) ≤ P (Q L z) * (P.prod (cellLaw l)) (flipAt E z) := by
    by_cases hz : z ∈ L.toFinset
    · have he' : T z L = ∅ := by
        ext p
        simp only [T,Finset.insert_eq_of_mem hz,ne_self_iff_false,and_false,Set.ofPred_false]
      simp [he']
    · exact (hybrid_query_factor l L.toFinset z hz _ E (hmQuery L z) hE (hlocQuery L z)).le
  calc
    _ = (∑' L, P (A L)) * P Eᶜ := by
      change P E * _ = _
      rw [← measure_iUnion hdA hmLeaf,←he]
    _ = ∑' L, D (B L) := by
      rw [← ENNReal.tsum_mul_right]
      exact tsum_congr (fun L => (hybrid_leaf_factor l L.toFinset _ _ (hmLeaf L) hE.compl (hlocLeaf L)).symm)
    _ = D (⋃ L, B L) := (measure_iUnion hdB hB).symm
    _ ≤ D (⋃ z, ⋃ L, T z L) := measure_mono hhit
    _ ≤ ∑' z, ∑' L, D (T z L) :=
      (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun z => measure_iUnion_le _)
    _ ≤ ∑' z, ∑' L, P (Q L z) * (P.prod (cellLaw l)) (flipAt E z) :=
      ENNReal.tsum_le_tsum fun z => ENNReal.tsum_le_tsum (hT z)
    _ = _ := tsum_congr (fun z => ENNReal.tsum_mul_right)

private theorem unique_query_prefix {K L M : List Cell} {z : Cell} (hn : K.Nodup)
    (hL : (L++[z]).IsPrefix K) (hM : (M++[z]).IsPrefix K) : L=M := by
  have hlen {A : List Cell} (hA : (A++[z]).IsPrefix K) : A.length < K.length := by
    obtain ⟨B,rfl⟩ := hA
    simp
  have hget {A : List Cell} (hA : (A++[z]).IsPrefix K) : K[A.length]'(hlen hA) = z := by
    obtain ⟨B,rfl⟩ := hA
    simp
  have htake {A : List Cell} (hA : (A++[z]).IsPrefix K) : K.take A.length = A := by
    obtain ⟨B,rfl⟩ := hA
    simp [List.append_assoc]
  have he : L.length = M.length := hn.getElem_inj_iff.mp ((hget hL).trans (hget hM).symm)
  exact (htake hL).symm.trans ((congrArg (fun n => K.take n) he).trans (htake hM))

theorem tsum_queryPrefix_eq_revealment (l : ℝ≥0) (read : Sample → List Cell)
    (hn : ∀ x, (read x).Nodup) (z : Cell) (hm : ∀ L, MeasurableSet (queryPrefix read L z)) :
    (∑' L, processLaw l (queryPrefix read L z)) = processLaw l {x | z ∈ read x} := by
  have hd : Pairwise (fun L M => Disjoint (queryPrefix read L z) (queryPrefix read M z)) := by
    intro L M h
    exact Set.disjoint_left.mpr (fun x hx hy => h (unique_query_prefix (hn x) hx hy))
  rw [← measure_iUnion hd hm]
  congr 1
  ext x
  constructor
  · intro h
    obtain ⟨L,⟨s,hs⟩⟩ := mem_iUnion.mp h
    change z ∈ read x
    rw [←hs]
    simp
  · intro h
    obtain ⟨L,M,hs⟩ := List.mem_iff_append.mp h
    exact mem_iUnion.mpr ⟨L,⟨M,by simpa [List.append_assoc] using hs.symm⟩⟩

/-- The standard revealment form for a Poisson configuration, with an explicit
add-one pivotal coefficient and without a finite-alphabet assumption on the cells. -/
theorem osss_add_one (l : ℝ≥0) (B : Set Plane → Prop) (hE : MeasurableSet {x : Sample | B (sites x)})
    (hinc : ∀ s t : Set Plane, s ⊆ t → B s → B t) (read : Sample → List Cell)
    (hn : ∀ x, (read x).Nodup)
    (hmLeaf : ∀ L, MeasurableSet (successfulLeaf read {x | B (sites x)} L))
    (hlocLeaf : ∀ L, DependsOn (fun x : Sample => x ∈ successfulLeaf read {u | B (sites u)} L)
      (L.toFinset : Set Cell))
    (hmQuery : ∀ L z, MeasurableSet (queryPrefix read L z))
    (hlocQuery : ∀ L z, DependsOn (fun x : Sample => x ∈ queryPrefix read L z) (L.toFinset : Set Cell)) :
    processLaw l {x | B (sites x)} * processLaw l {x | ¬B (sites x)} ≤
      (2*influenceConstant l) * ∑' z : Cell, processLaw l {x | z ∈ read x} * processLaw l (pivotal B z) := by
  refine (osss_poisson_cells l _ hE read hmLeaf hlocLeaf hmQuery hlocQuery).trans ?_
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro z
  rw [tsum_queryPrefix_eq_revealment l read hn z (fun L => hmQuery L z)]
  exact (mul_le_mul_right (cell_resampling_influence_le l z B hE hinc) _).trans_eq (by ring)

end OMA.S_mo_128912.Sprinkling
end

section
/-! A terminating, measurable exploration of a finite family of Poisson cells.
The next cell is the first eligible unseen cell in a fixed ordering. -/
namespace OMA.S_mo_128912.CellSearch

open Set MeasureTheory

private instance CellSearch_inst_1 : MeasurableSpace (Option Cell) := ⊤
private instance CellSearch_inst_2 : DiscreteMeasurableSpace (Option Cell) := ⟨fun _ => trivial⟩

noncomputable def first : List Cell → (Cell → Prop) → Option Cell
  | [],_ => none
  | z::rest,test => by classical exact if test z then some z else first rest test

theorem first_some {L : List Cell} {test : Cell → Prop} {z : Cell}
    (h : first L test = some z) : z ∈ L ∧ test z := by
  classical
  induction L with
  | nil => simp [first] at h
  | cons a L ih =>
    by_cases ha : test a
    · simpa [first,ha] using (show (some a : Option Cell)=some z → z∈a::L ∧ test z from fun eq => by
        obtain rfl := Option.some.inj eq; simp [ha]) (by simpa [first,ha] using h)
    · obtain ⟨hz,ht⟩ := ih (by simpa [first,ha] using h)
      exact ⟨List.mem_cons_of_mem _ hz,ht⟩

theorem first_none {L : List Cell} {test : Cell → Prop} (h : first L test = none) :
    ∀ z ∈ L, ¬test z := by
  classical
  induction L with
  | nil => simp
  | cons a L ih =>
    by_cases ha : test a
    · simp [first,ha] at h
    · simpa [ha] using (show ∀ z, z=a ∨ z∈L → ¬test z from fun z hz => hz.elim
        (fun e => e ▸ ha) (ih (by simpa [first,ha] using h) z))

theorem first_measurable {T : Cell → Sample → Prop} (hT : ∀ z, MeasurableSet {ω | T z ω})
    (L : List Cell) : Measurable (fun ω => first L (fun z => T z ω)) := by
  classical
  induction L with
  | nil => exact measurable_const
  | cons z L ih => exact Measurable.ite (hT z) measurable_const ih

noncomputable def next (F : Finset Cell) (T : Finset Cell → Cell → Sample → Prop)
    (L : List Cell) (ω : Sample) : Option Cell :=
  first F.toList (fun z => z ∉ L ∧ T L.toFinset z ω)

theorem next_measurable (F : Finset Cell) {T : Finset Cell → Cell → Sample → Prop}
    (hT : ∀ S z, MeasurableSet {ω | T S z ω}) (L : List Cell) : Measurable (next F T L) :=
  first_measurable (fun z => (MeasurableSet.const _).inter (hT _ z)) _

theorem next_depends (F : Finset Cell) {T : Finset Cell → Cell → Sample → Prop}
    (hT : ∀ S z, DependsOn (T S z) (S : Set Cell)) (L : List Cell) :
    DependsOn (next F T L) (L.toFinset : Set Cell) := by
  intro x y h
  unfold next
  congr 1
  funext z
  rw [hT _ z h]

noncomputable def explore (F : Finset Cell) (T : Finset Cell → Cell → Sample → Prop) :
    ℕ → List Cell → Sample → List Cell
  | 0,_,_ => []
  | n+1,L,ω => match next F T L ω with
    | none => []
    | some z => z :: explore F T n (L++[z]) ω

theorem measurableSet_explore_eq (F : Finset Cell) {T : Finset Cell → Cell → Sample → Prop}
    (hT : ∀ S z, MeasurableSet {ω | T S z ω}) (n : ℕ) (L M : List Cell) :
    MeasurableSet {ω | explore F T n L ω = M} := by
  induction n generalizing L M with
  | zero => exact MeasurableSet.const (([] : List Cell)=M)
  | succ n ih =>
    have hm := next_measurable F hT L
    cases M with
    | nil =>
      have h (ω : Sample) : explore F T (n+1) L ω = [] ↔ next F T L ω = none := by
        cases H : next F T L ω <;> simp [explore,H]
      simp only [h]
      exact measurableSet_eq_fun hm measurable_const
    | cons z M =>
      have h (ω : Sample) : explore F T (n+1) L ω = z::M ↔
          next F T L ω = some z ∧ explore F T n (L++[z]) ω = M := by
        cases H : next F T L ω with
        | none => simp [explore,H]
        | some a => by_cases ha : a=z <;> simp [explore,H,ha]
      simp only [h]
      exact (measurableSet_eq_fun hm measurable_const).inter (ih _ _)

theorem explore_congr (F : Finset Cell) {T : Finset Cell → Cell → Sample → Prop}
    (hT : ∀ S z, DependsOn (T S z) (S : Set Cell)) (n : ℕ) (L : List Cell) (x y : Sample)
    (h : ∀ i ∈ L++explore F T n L x, x i = y i) :
    explore F T n L x = explore F T n L y := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have hp : next F T L x = next F T L y := next_depends F hT L (fun i hi => h i
      (List.mem_append_left _ (List.mem_toFinset.mp hi)))
    cases H : next F T L x with
    | none => simp [explore,H,←hp]
    | some z =>
      have hy := hp.symm.trans H
      simp only [explore,H,hy,List.cons.injEq,true_and]
      apply ih
      simpa [explore,H,List.append_assoc] using h

theorem prefix_transfer (F : Finset Cell) {T : Finset Cell → Cell → Sample → Prop}
    (hT : ∀ S z, DependsOn (T S z) (S : Set Cell)) (n : ℕ) (L M : List Cell) (z : Cell)
    (x y : Sample) (hp : (M++[z]).IsPrefix (explore F T n L x))
    (h : ∀ i ∈ L++M, x i=y i) : (M++[z]).IsPrefix (explore F T n L y) := by
  induction n generalizing L M with
  | zero => simpa [explore] using hp
  | succ n ih =>
    have hn : next F T L x = next F T L y := next_depends F hT L
      (fun i hi => h i (List.mem_append_left _ (List.mem_toFinset.mp hi)))
    cases H : next F T L x with
    | none => simpa [explore,H,←hn] using hp
    | some a =>
      have hy := hn.symm.trans H
      simp only [explore,H] at hp
      simp only [explore,hy]
      cases M with
      | nil => simpa using hp
      | cons b M =>
        simp only [List.cons_append,List.cons_prefix_cons] at hp ⊢
        obtain ⟨rfl,hpre⟩ := hp
        exact ⟨rfl,ih (L++[b]) M hpre (by simpa [List.append_assoc] using h)⟩

theorem terminal (F : Finset Cell) (T : Finset Cell → Cell → Sample → Prop) (ω : Sample)
    (n : ℕ) (L : List Cell) (hL : L.Nodup) (hF : ∀ z∈L, z∈F) (hn : F.card ≤ L.length+n) :
    let R := L++explore F T n L ω
    R.Nodup ∧ (∀ z∈R, z∈F) ∧ ∀ z∈F, T R.toFinset z ω → z∈R := by
  induction n generalizing L with
  | zero =>
    simp only [explore,List.append_nil,Nat.add_zero] at hn ⊢
    have hsub : L.toFinset ⊆ F := fun z hz => hF z (List.mem_toFinset.mp hz)
    have hcard : F.card ≤ L.toFinset.card := by simpa [List.toFinset_card_of_nodup hL] using hn
    have he := Finset.eq_of_subset_of_card_le hsub hcard
    exact ⟨hL,hF,fun z hz _ => List.mem_toFinset.mp (he ▸ hz)⟩
  | succ n ih =>
    cases H : next F T L ω with
    | none =>
      simp only [explore,H,List.append_nil]
      exact ⟨hL,hF,fun z hz ht => by
        by_contra h
        exact first_none H z (Finset.mem_toList.mpr hz) ⟨h,ht⟩⟩
    | some z =>
      obtain ⟨hzF,hz,hT⟩ := first_some H
      have hzn : (L++[z]).Nodup := List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨hz,hL⟩)
      have hzF' : z∈F := Finset.mem_toList.mp hzF
      have hmem : ∀ a∈L++[z], a∈F := by
        intro a ha
        rcases List.mem_append.mp ha with h|h
        · exact hF a h
        · exact (List.mem_singleton.mp h) ▸ hzF'
      simpa [explore,H,List.append_assoc] using ih (L++[z]) hzn hmem (by simp; omega)

noncomputable def read (F : Finset Cell) (T : Finset Cell → Cell → Sample → Prop) :
    Sample → List Cell := explore F T F.card []

theorem read_terminal (F : Finset Cell) (T : Finset Cell → Cell → Sample → Prop) (ω : Sample) :
    (read F T ω).Nodup ∧ (∀ z∈read F T ω, z∈F) ∧
      ∀ z∈F, T (read F T ω).toFinset z ω → z∈read F T ω := by
  simpa [read] using terminal F T ω F.card [] (by simp) (by simp) (by simp)

theorem read_was_eligible (F : Finset Cell) (T : Finset Cell → Cell → Sample → Prop)
    (ω : Sample) (z : Cell) (hz : z∈read F T ω) : ∃ S, T S z ω := by
  have H (n : ℕ) (L : List Cell) (hx : z∈explore F T n L ω) : ∃ S, T S z ω := by
    induction n generalizing L with
    | zero => simp [explore] at hx
    | succ n ih =>
      cases hn : next F T L ω with
      | none => simp [explore,hn] at hx
      | some a =>
        simp only [explore,hn,List.mem_cons] at hx
        rcases hx with rfl|hh
        · exact ⟨_,(first_some hn).2.2⟩
        · exact ih _ hh
  exact H _ _ hz

theorem query_measurable (F : Finset Cell) {T : Finset Cell → Cell → Sample → Prop}
    (hT : ∀ S z, MeasurableSet {ω | T S z ω}) (L : List Cell) (z : Cell) :
    MeasurableSet (Sprinkling.queryPrefix (read F T) L z) := by
  have he : Sprinkling.queryPrefix (read F T) L z =
      ⋃ M : List Cell, {ω | read F T ω=M} ∩ {ω : Sample | (L++[z]).IsPrefix M} := by
    ext x
    refine ⟨fun h => Set.mem_iUnion.mpr ⟨_,rfl,h⟩,?_⟩
    intro h
    obtain ⟨M,hp,hq⟩ := Set.mem_iUnion.mp h
    change read F T x=M at hp
    change (L++[z]).IsPrefix (read F T x)
    rw [hp]
    exact hq
  rw [he]
  exact .iUnion fun M => (measurableSet_explore_eq F hT _ _ M).inter (MeasurableSet.const _)

theorem query_depends (F : Finset Cell) {T : Finset Cell → Cell → Sample → Prop}
    (hT : ∀ S z, DependsOn (T S z) (S : Set Cell)) (L : List Cell) (z : Cell) :
    DependsOn (fun ω => ω∈Sprinkling.queryPrefix (read F T) L z) (L.toFinset : Set Cell) := by
  intro x y h
  exact propext ⟨fun hx => prefix_transfer F hT _ [] L z x y hx
    (fun i hi => h i (List.mem_toFinset.mpr (by simpa using hi))),
    fun hy => prefix_transfer F hT _ [] L z y x hy
    (fun i hi => (h i (List.mem_toFinset.mpr (by simpa using hi))).symm)⟩

theorem leaf_measurable (F : Finset Cell) {T : Finset Cell → Cell → Sample → Prop}
    (hT : ∀ S z, MeasurableSet {ω | T S z ω}) {E : Set Sample} (hE : MeasurableSet E) (L : List Cell) :
    MeasurableSet (Sprinkling.successfulLeaf (read F T) E L) :=
  (measurableSet_explore_eq F hT F.card [] L).inter hE

theorem leaf_depends (F : Finset Cell) {T : Finset Cell → Cell → Sample → Prop}
    (hT : ∀ S z, DependsOn (T S z) (S : Set Cell)) (E : Set Sample) (G : Finset Cell → Sample → Prop)
    (hG : ∀ S, DependsOn (G S) (S : Set Cell)) (hdec : ∀ ω, ω∈E ↔ G (read F T ω).toFinset ω)
    (L : List Cell) : DependsOn (fun ω => ω∈Sprinkling.successfulLeaf (read F T) E L)
      (L.toFinset : Set Cell) := by
  intro x y h
  have transfer (a b : Sample) (hh : ∀ i∈L, a i=b i)
      (ha : a∈Sprinkling.successfulLeaf (read F T) E L) :
      b∈Sprinkling.successfulLeaf (read F T) E L := by
    obtain ⟨hL,ha⟩ := ha
    have hL' : explore F T F.card [] a = L := hL
    have He : read F T a = read F T b := explore_congr F hT _ [] a b (by simpa only [List.nil_append,hL'] using hh)
    have hbL := He.symm.trans hL
    refine ⟨hbL,(hdec b).mpr ?_⟩
    have hg : G L.toFinset a := hL ▸ (hdec a).mp ha
    rw [hbL,← hG L.toFinset (fun i hi => hh i (List.mem_toFinset.mp hi))]
    exact hg
  exact propext ⟨transfer x y (fun i hi => h i (List.mem_toFinset.mpr hi)),
    transfer y x (fun i hi => (h i (List.mem_toFinset.mpr hi)).symm)⟩

end OMA.S_mo_128912.CellSearch
end

section
/-! Explore only the raw Gilbert components meeting a fixed shell. The stopped
search certifies the original, augmented one-arm event. -/
namespace OMA.S_mo_128912.Sprinkling

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal NNReal

def clip (S : Finset Cell) (ω : Sample) : Sample := fun z => if z∈S then ω z else (0,fun _ => 0)
def known (S : Finset Cell) (ω : Sample) : Set Plane := sites (clip S ω)

theorem measurable_clip (S : Finset Cell) : Measurable (clip S) := by
  apply measurable_pi_lambda
  intro z
  by_cases hz : z∈S
  · simp only [clip,if_pos hz]
    exact measurable_pi_apply _
  · simp only [clip,if_neg hz]
    exact measurable_const

theorem known_iff (S : Finset Cell) (ω : Sample) (x : Plane) :
    x∈known S ω ↔ ∃ z∈S, ∃ j<(ω z).1, x=position z ((ω z).2 j) := by
  constructor
  · rintro ⟨z,j,hj,hx⟩
    by_cases hz : z∈S
    · exact ⟨z,hz,j,by simpa [clip,hz] using hj,by simpa [clip,hz] using hx⟩
    · simp [clip,hz] at hj
  · rintro ⟨z,hz,j,hj,hx⟩
    exact ⟨z,j,by simpa [clip,hz] using hj,by simpa [clip,hz] using hx⟩

theorem known_mono {S F : Finset Cell} (h : S⊆F) (ω : Sample) : known S ω ⊆ known F ω := by
  intro x hx
  obtain ⟨z,hz,j,hj,hx⟩ := (known_iff _ _ _).mp hx
  exact (known_iff _ _ _).mpr ⟨z,h hz,j,hj,hx⟩

theorem known_subset_sites (S : Finset Cell) (ω : Sample) : known S ω ⊆ sites ω := by
  intro x hx
  obtain ⟨z,_,j,hj,hx⟩ := (known_iff _ _ _).mp hx
  exact ⟨z,j,hj,hx⟩

/-- Initial cells meet the buffered circle. Later cells neighbor a revealed
point whose real component meets the shell of width one. -/
def eligible (k : ℝ) (S : Finset Cell) (z : Cell) (ω : Sample) : Prop :=
  |dist 0 (cellCenter z)-k| ≤ 2 ∨
    ∃ a∈S, z∈PoissonPaths.steps a ∧ shellContact a k 1 (known S ω)

theorem measurableSet_eligible (k : ℝ) (S : Finset Cell) (z : Cell) :
    MeasurableSet {ω | eligible k S z ω} := by
  unfold eligible
  simp only [Set.ofPred_or,Set.ofPred_exists,Set.ofPred_and]
  refine (MeasurableSet.const _).union (.iUnion fun a => ?_)
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    ((measurableSet_shellContact a k 1).preimage (measurable_clip S)))

theorem eligible_depends (k : ℝ) (S : Finset Cell) (z : Cell) :
    DependsOn (eligible k S z) (S : Set Cell) := by
  intro x y h
  have he : clip S x = clip S y := by
    funext i
    by_cases hi : i∈S
    · simp [clip,hi,h i hi]
    · simp [clip,hi]
  unfold eligible known
  rw [he]

private theorem shell_vertex_read (k : ℝ) (F S : Finset Cell) (ω : Sample)
    (hstable : ∀ z∈F, eligible k S z ω → z∈S) {x : known F ω} (hs : |dist 0 x.val-k| ≤ 1) :
    x.val ∈ known S ω := by
  obtain ⟨z,hz,j,hj,hx⟩ := (known_iff _ _ _).mp x.property
  have hcell : x.val∈Mecke.cellSquare z := hx ▸ PoissonPaths.position_inCell z _
  have hdist := dist_center_lt_one hcell
  have ht : |dist 0 (cellCenter z)-dist 0 x.val| ≤ dist x.val (cellCenter z) := by
    simpa [dist_comm] using abs_dist_sub_le (cellCenter z) x.val 0
  have hnear := abs_sub_le (dist 0 (cellCenter z)) (dist 0 x.val) k
  exact (known_iff _ _ _).mpr ⟨z,hstable _ hz (Or.inl (by linarith)),j,hj,hx⟩

private theorem close_step (k : ℝ) (F S : Finset Cell) (ω : Sample)
    (hstable : ∀ z∈F, eligible k S z ω → z∈S) (c : known S ω) (hc : |dist 0 c.val-k|≤1)
    {u v : known F ω} (hadj : (pointGraph (known F ω)).Adj u v)
    (hu : ∃ a : known S ω, a.val=u.val ∧ (pointGraph (known S ω)).Reachable c a) :
    ∃ a : known S ω, a.val=v.val ∧ (pointGraph (known S ω)).Reachable c a := by
  obtain ⟨a,ha,hca⟩ := hu
  obtain ⟨i,hi,j,hj,hpi⟩ := (known_iff _ _ _).mp a.property
  obtain ⟨b,hb,t,ht,hpb⟩ := (known_iff _ _ _).mp v.property
  have hci : a.val ∈ Mecke.cellSquare i := hpi ▸ PoissonPaths.position_inCell i _
  have hcb : v.val ∈ Mecke.cellSquare b := hpb ▸ PoissonPaths.position_inCell b _
  have hd : dist a.val v.val < 1 := ha ▸ hadj.2
  have he : eligible k S b ω := Or.inr ⟨i,hi,PoissonPaths.cell_step_of_dist hci hcb hd,a,c,hci,hc,hca.symm⟩
  let v' : known S ω := ⟨v.val,(known_iff _ _ _).mpr ⟨b,hstable b hb he,t,ht,hpb⟩⟩
  have he' : (pointGraph (known S ω)).Adj a v' := by
    exact ⟨fun H => hadj.1 (Subtype.ext (ha.symm.trans (congrArg (fun q : known S ω => q.val) H))),hd⟩
  exact ⟨v',rfl,hca.trans he'.reachable⟩

private theorem close_walk (k : ℝ) (F S : Finset Cell) (ω : Sample)
    (hstable : ∀ z∈F, eligible k S z ω → z∈S) (c : known S ω) (hc : |dist 0 c.val-k|≤1)
    {u v : known F ω} (w : (pointGraph (known F ω)).Walk u v)
    (hu : ∃ a : known S ω, a.val=u.val ∧ (pointGraph (known S ω)).Reachable c a) :
    ∃ a : known S ω, a.val=v.val ∧ (pointGraph (known S ω)).Reachable c a := by
  induction w with
  | nil => exact hu
  | cons h w ih => exact ih (close_step k F S ω hstable c hc h hu)

private theorem walk_meets_shell {s : Set Plane} {x y : s} (w : (pointGraph s).Walk x y) (k : ℝ)
    (hx : dist 0 x.val ≤ k) (hy : k ≤ dist 0 y.val) : ∃ c∈w.support, |dist 0 c.val-k| ≤ 1 := by
  induction w with
  | @nil a => exact ⟨a,by simp,by rw [hx.antisymm hy]; norm_num⟩
  | @cons a b d hab w ih =>
    by_cases h : |dist 0 a.val-k|≤1
    · exact ⟨a,by simp,h⟩
    have hb : dist 0 b.val ≤ k := by
      rw [abs_of_nonpos (sub_nonpos.mpr hx)] at h
      have hd : dist a.val b.val < 1 := hab.2
      linarith [dist_triangle (0:Plane) a.val b.val]
    obtain ⟨c,hc,hk⟩ := ih hb hy
    exact ⟨c,List.mem_cons_of_mem _ hc,hk⟩

/-- At a stable search window the original one-arm event is decided. This is
pointwise, including boundary marks and repeated positions. -/
theorem oneArm_of_stable {N : ℕ} {k : ℝ} (hk : 1 ≤ k) (hkN : k ≤ (N:ℝ))
    (ω : Sample) (S : Finset Cell)
    (hstable : ∀ z∈Mecke.cellBox (N+1), eligible k S z ω → z∈S) :
    oneArm (N:ℝ) (sites ω) ↔ oneArm (N:ℝ) (known S ω) := by
  let F := Mecke.cellBox (N+1)
  constructor
  · intro h
    have hclip : oneArm (N:ℝ) (known F ω) := by
      have he : oneArm (N:ℝ) (sites ω) = oneArm (N:ℝ) (sites (clip F ω)) :=
        oneArm_dependsOn N (fun i (hi : i∈F) => by simp [clip,hi])
      exact he ▸ h
    obtain ⟨b,hb,x,y,hy,hx,⟨p⟩⟩ := rawAttached_of_oneArm (by linarith : 0<(N:ℝ)) hclip
    have hky : k ≤ dist 0 y.val := hkN.trans (hy ▸ hb)
    obtain ⟨c,hc,hk'⟩ := walk_meets_shell p k (hx.le.trans hk) hky
    let c' : known S ω := ⟨c.val,shell_vertex_read k F S ω hstable hk'⟩
    have hstart : ∃ v : known S ω, v.val=c.val ∧ (pointGraph (known S ω)).Reachable c' v :=
      ⟨c',rfl,SimpleGraph.Reachable.rfl⟩
    obtain ⟨a,ha,hca⟩ := close_walk k F S ω hstable c' hk' (p.takeUntil c hc).reverse hstart
    obtain ⟨d,hd,hcd⟩ := close_walk k F S ω hstable c' hk' (p.dropUntil c hc) hstart
    have had : (pointGraph (known S ω)).Reachable a d := hca.symm.trans hcd
    have has : dist a.val (0:Plane)<1 := by simpa [ha,dist_comm] using hx
    have hds : (N:ℝ) ≤ dist 0 d.val := by simpa [hd,hy] using hb
    simpa using oneArm_of_attachment 0 has hds had
  · exact oneArm_mono _ (known_subset_sites S ω)

end OMA.S_mo_128912.Sprinkling
end

section
/-! Revealing a cell during the actual shell search requires an attached
Poisson cluster arriving within three units of the chosen shell radius. -/
namespace OMA.S_mo_128912.Sprinkling
open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal NNReal

noncomputable def shellRead (N : ℕ) (k : ℝ) : Sample → List Cell :=
  CellSearch.read (Mecke.cellBox (N+1)) (eligible k)

theorem shell_osss (l : ℝ≥0) (N : ℕ) (k : ℝ) (hk : 1≤k) (hkN : k≤N) :
    processLaw l {ω | oneArm (N:ℝ) (sites ω)} * processLaw l {ω | ¬oneArm (N:ℝ) (sites ω)} ≤
    (2*influenceConstant l) * ∑ z ∈ Mecke.cellBox (N+1),
      processLaw l {ω | z∈shellRead N k ω} * processLaw l (pivotal (oneArm (N:ℝ)) z) := by
  classical
  let F := Mecke.cellBox (N+1)
  have hG (S : Finset Cell) : DependsOn (fun ω => oneArm (N:ℝ) (known S ω)) (S : Set Cell) := by
    intro x y h
    have he : clip S x = clip S y := by
      funext i
      by_cases hi : i∈S
      · simp [clip,hi,h i hi]
      · simp [clip,hi]
    exact congrArg (fun u => oneArm (N:ℝ) (sites u)) he
  have hdec (ω : Sample) : oneArm (N:ℝ) (sites ω) ↔ oneArm (N:ℝ) (known (shellRead N k ω).toFinset ω) :=
    oneArm_of_stable hk hkN ω _ (fun z hz he => List.mem_toFinset.mpr
      ((CellSearch.read_terminal F (eligible k) ω).2.2 z hz he))
  have h := osss_add_one l _ (measurableSet_oneArm _) (fun _ _ H => oneArm_mono _ H)
    (shellRead N k) (fun ω => (CellSearch.read_terminal F (eligible k) ω).1)
    (CellSearch.leaf_measurable F (measurableSet_eligible k) (measurableSet_oneArm _))
    (CellSearch.leaf_depends F (eligible_depends k) _ _ hG hdec)
    (CellSearch.query_measurable F (measurableSet_eligible k))
    (CellSearch.query_depends F (eligible_depends k))
  apply h.trans_eq
  congr 1
  apply tsum_eq_sum
  intro z hz
  have he : {ω : Sample | z∈shellRead N k ω} = ∅ := eq_empty_iff_forall_notMem.mpr
    (fun ω hω => hz ((CellSearch.read_terminal F (eligible k) ω).2.1 z hω))
  simp [he]

theorem step_reverse {a z : Cell} (h : z∈PoissonPaths.steps a) : a∈PoissonPaths.steps z := by
  simp only [PoissonPaths.steps,Finset.mem_product,Finset.mem_Icc] at *
  omega

theorem dist_center_step_le_two {a z : Cell} (h : a∈PoissonPaths.steps z) :
    dist (cellCenter z) (cellCenter a) ≤ 2 := by
  simp only [PoissonPaths.steps,Finset.mem_product,Finset.mem_Icc] at h
  obtain ⟨⟨hx,hx'⟩,hy,hy'⟩ := h
  have x0 : (z.1:ℝ)-1 ≤ a.1 := by exact_mod_cast hx
  have x1 : (a.1:ℝ) ≤ z.1+1 := by exact_mod_cast hx'
  have y0 : (z.2:ℝ)-1 ≤ a.2 := by exact_mod_cast hy
  have y1 : (a.2:ℝ) ≤ z.2+1 := by exact_mod_cast hy'
  have h0 : |((z.1:ℝ)+1/2)-((a.1:ℝ)+1/2)| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have h1 : |((z.2:ℝ)+1/2)-((a.2:ℝ)+1/2)| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have he : dist (cellCenter z) (cellCenter a)^2 =
      |((z.1:ℝ)+1/2)-((a.1:ℝ)+1/2)|^2+|((z.2:ℝ)+1/2)-((a.2:ℝ)+1/2)|^2 := by
    simp [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two,Real.dist_eq,cellCenter]
  nlinarith [pow_le_pow_left₀ (abs_nonneg _) h0 2, pow_le_pow_left₀ (abs_nonneg _) h1 2,
    dist_nonneg (x := cellCenter z) (y := cellCenter a)]

theorem oneArm_nonpositive {r : ℝ} (hr : r≤0) (s : Set Plane) : oneArm r s := by
  refine ⟨0,by simpa using hr,?_⟩
  have hz : (0:Plane)∈vertices s := Set.mem_insert _ _
  simp [hops,hz]

theorem armAntitone (l : ℝ≥0) {s t : ℝ} (h : s≤t) :
    processLaw l {ω | oneArm t (sites ω)} ≤ processLaw l {ω | oneArm s (sites ω)} :=
  measure_mono (fun _ ⟨x,hx,hc⟩ => ⟨x,h.trans hx,hc⟩)

theorem arm_nonpositive_prob (l : ℝ≥0) {r : ℝ} (h : r≤0) :
    processLaw l {ω | oneArm r (sites ω)} = 1 := by
  have e : {ω : Sample | oneArm r (sites ω)} = univ := eq_univ_of_forall (fun ω => oneArm_nonpositive h _)
  rw [e,measure_univ]

theorem shellRead_probability_le (l : ℝ≥0) (N : ℕ) (k : ℝ) (z : Cell) :
    processLaw l {ω | z∈shellRead N k ω} ≤
      9*processLaw l {ω | oneArm (|dist 0 (cellCenter z)-k|-3) (sites ω)} := by
  classical
  by_cases hn : |dist 0 (cellCenter z)-k| ≤ 2
  · rw [arm_nonpositive_prob l (by linarith)]
    simpa only [mul_one] using (prob_le_one (μ := processLaw l)).trans (show (1:ℝ≥0∞)≤9 by norm_num)
  let A (a : Cell) := {ω : Sample | shellContact a k 1 (sites ω)}
  have hsub : {ω : Sample | z∈shellRead N k ω} ⊆ ⋃ a∈PoissonPaths.steps z, A a := by
    intro ω hω
    obtain ⟨S,hh⟩ := CellSearch.read_was_eligible (Mecke.cellBox (N+1)) (eligible k) ω z hω
    obtain ⟨a,ha,hz,hc⟩ := hh.resolve_left hn
    exact mem_iUnion₂.mpr ⟨a,step_reverse hz,shellContact_mono (known_subset_sites S ω) a k 1 hc⟩
  calc
    _ ≤ processLaw l (⋃ a∈PoissonPaths.steps z, A a) := measure_mono hsub
    _ ≤ ∑ a ∈ PoissonPaths.steps z, processLaw l (A a) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _a ∈ PoissonPaths.steps z, processLaw l {ω | oneArm (|dist 0 (cellCenter z)-k|-3) (sites ω)} := by
      apply Finset.sum_le_sum
      intro a ha
      apply (measure_shellContact_le l a k 1).trans
      apply armAntitone
      have hx : |dist 0 (cellCenter z)-dist 0 (cellCenter a)|≤dist (cellCenter z) (cellCenter a) := by
        simpa only [dist_comm 0 (cellCenter z),dist_comm 0 (cellCenter a)] using
          abs_dist_sub_le (cellCenter z) (cellCenter a) 0
      linarith [abs_sub_le (dist 0 (cellCenter z)) (dist 0 (cellCenter a)) k,
        dist_center_step_le_two ha]
    _ = _ := by simp [nsmul_eq_mul]

end OMA.S_mo_128912.Sprinkling
end

section
/-! Averaging the revealment over integer radii gives the finite radial
susceptibility factor in the one-arm differential inequality. -/
namespace OMA.S_mo_128912.Sprinkling
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

private def radiusIndex (m k : ℕ) := (m-k+(k-m))-4

private theorem index_mass (N m j : ℕ) :
    ((Finset.range N).filter (fun i => radiusIndex m (i+1)=j)).card ≤ 10 := by
  let left := (Finset.range 5).image (fun t : ℕ => (m-(j+t))-1)
  let right := (Finset.range 5).image (fun t : ℕ => (m+(j+t))-1)
  have h : (Finset.range N).filter (fun i => radiusIndex m (i+1)=j) ⊆ left ∪ right := by
    intro i hi
    have hj := (Finset.mem_filter.mp hi).2
    unfold radiusIndex at hj
    let t := (m-(i+1)+(i+1-m))-j
    have ht : t∈Finset.range 5 := Finset.mem_range.mpr (by dsimp [t]; omega)
    by_cases hh : i+1 ≤ m
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t,ht,by dsimp [t]; omega⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t,ht,by dsimp [t]; omega⟩)
  have hl : left.card ≤ 5 := (Finset.card_image_le).trans_eq (Finset.card_range _)
  have hr : right.card ≤ 5 := (Finset.card_image_le).trans_eq (Finset.card_range _)
  exact (Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans (by omega))

private theorem index_lower (N k : ℕ) (hk : k≤N) (d : ℝ) (hd : 0≤d)
    (hp : 0<radiusIndex (min ⌊d⌋₊ N) k) :
    (radiusIndex (min ⌊d⌋₊ N) k : ℝ) ≤ |d-(k:ℝ)|-3 := by
  let m := min ⌊d⌋₊ N
  have hm : (m:ℝ)≤d := (by exact_mod_cast min_le_left ⌊d⌋₊ N : (m:ℝ)≤(⌊d⌋₊:ℝ)).trans (Nat.floor_le hd)
  have hb := Nat.lt_floor_add_one d
  change 0 < (m-k+(k-m))-4 at hp
  change (((m-k+(k-m))-4:ℕ):ℝ) ≤ _
  by_cases he : k≤ m
  · have h1 : (k:ℝ)≤ m := by exact_mod_cast he
    have h4 : 4≤ m-k := by omega
    rw [Nat.sub_eq_zero_of_le he,add_zero,Nat.cast_sub h4,Nat.cast_sub he,abs_of_nonneg (by linarith)]
    norm_num
    linarith
  · have he' : m≤k := by omega
    have h4 : 4≤k-m := by omega
    have hmn : m<N := by omega
    have hfloor : m=⌊d⌋₊ := by dsimp [m] at *; omega
    have hb' : d<(m:ℝ)+1 := by simpa only [hfloor] using hb
    rw [Nat.sub_eq_zero_of_le he',zero_add,Nat.cast_sub h4,Nat.cast_sub he']
    norm_num
    linarith [neg_abs_le (d-(k:ℝ))]

theorem sum_shell_probabilities (l : ℝ≥0) (N : ℕ) (d : ℝ) (hd : 0≤d) :
    (∑ i ∈ Finset.range N, processLaw l {ω | oneArm (|d-((i:ℝ)+1)|-3) (sites ω)}) ≤
      10*∑ j ∈ Finset.range (N+1), processLaw l {ω | oneArm (j:ℝ) (sites ω)} := by
  classical
  let m := min ⌊d⌋₊ N
  let g (i : ℕ) := radiusIndex m (i+1)
  let f (j : ℕ) := processLaw l {ω | oneArm (j:ℝ) (sites ω)}
  have hm : m≤N := min_le_right _ _
  have hg (i : ℕ) (hi : i∈Finset.range N) : g i ∈ Finset.range (N+1) := by
    have hi' := Finset.mem_range.mp hi
    apply Finset.mem_range.mpr
    dsimp [g,radiusIndex]
    omega
  calc
    _ ≤ ∑ i ∈ Finset.range N, f (g i) := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases he : g i=0
      · rw [he]
        simp only [f,Nat.cast_zero,arm_nonpositive_prob l (le_refl (0:ℝ))]
        exact prob_le_one
      · apply armAntitone
        have hh := index_lower N (i+1) (Finset.mem_range.mp hi) d hd (Nat.pos_of_ne_zero he)
        simpa [m,g] using hh
    _ = ∑ j ∈ Finset.range (N+1), ∑ _i ∈ (Finset.range N).filter (fun i => g i=j), f j :=
      (Finset.sum_fiberwise_of_maps_to' hg f).symm
    _ ≤ ∑ j ∈ Finset.range (N+1), 10*f j := by
      apply Finset.sum_le_sum
      intro j hj
      rw [Finset.sum_const,nsmul_eq_mul]
      gcongr
      exact_mod_cast index_mass N m j
    _ = _ := (Finset.mul_sum _ _ _).symm

theorem averaged_shell_revealment (l : ℝ≥0) (N : ℕ) (z : Cell) :
    (∑ i ∈ Finset.range N, processLaw l {ω | z∈shellRead N ((i:ℝ)+1) ω}) ≤
      90 * ∑ j ∈ Finset.range (N+1), processLaw l {ω | oneArm (j:ℝ) (sites ω)} := by
  calc
    _ ≤ ∑ i ∈ Finset.range N, 9*processLaw l {ω | oneArm (|dist 0 (cellCenter z)-((i:ℝ)+1)|-3) (sites ω)} :=
      Finset.sum_le_sum (fun i _ => shellRead_probability_le l N _ z)
    _ = _ := (Finset.mul_sum _ _ _).symm
    _ ≤ 9*(10*∑ j ∈ Finset.range (N+1), processLaw l {ω | oneArm (j:ℝ) (sites ω)}) :=
      by gcongr; exact sum_shell_probabilities l N _ dist_nonneg
    _ = _ := by rw [←mul_assoc]; norm_num

end OMA.S_mo_128912.Sprinkling
end

section
/-! Differential inequality for the actual intensity-indexed planar Poisson
one-arm probabilities. All revealments, pivotal probabilities, and the void
bound use the original process, including intensity zero. -/
namespace OMA.S_mo_128912.Sprinkling
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

noncomputable def armProbability (l : ℝ≥0) (N : ℕ) : ℝ :=
  (processLaw l).real {ω | oneArm (N:ℝ) (sites ω)}

noncomputable def armPivotalSum (l : ℝ≥0) (N : ℕ) : ℝ :=
  ∑ z ∈ Mecke.cellBox (N+1), (processLaw l).real (pivotal (oneArm (N:ℝ)) z)

theorem averaged_osss (l : ℝ≥0) (N : ℕ) :
    (N:ℝ≥0∞) * (processLaw l {ω | oneArm (N:ℝ) (sites ω)} *
      processLaw l {ω | ¬oneArm (N:ℝ) (sites ω)}) ≤
    (180*influenceConstant l) * (∑ j ∈ Finset.range (N+1), processLaw l {ω | oneArm (j:ℝ) (sites ω)}) *
      ∑ z ∈ Mecke.cellBox (N+1), processLaw l (pivotal (oneArm (N:ℝ)) z) := by
  classical
  let F := Mecke.cellBox (N+1)
  let p (z : Cell) := processLaw l (pivotal (oneArm (N:ℝ)) z)
  let q (z : Cell) (i : ℕ) := processLaw l {ω | z∈shellRead N ((i:ℝ)+1) ω}
  let V := processLaw l {ω | oneArm (N:ℝ) (sites ω)} * processLaw l {ω | ¬oneArm (N:ℝ) (sites ω)}
  let A := ∑ j ∈ Finset.range (N+1), processLaw l {ω | oneArm (j:ℝ) (sites ω)}
  change (N:ℝ≥0∞)*V ≤ (180*influenceConstant l)*A*∑ z∈F,p z
  calc
    _ = ∑ _i ∈ Finset.range N, V := by simp [nsmul_eq_mul]
    _ ≤ ∑ i ∈ Finset.range N, (2*influenceConstant l)*∑ z ∈ F, q z i*p z := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i+1≤N := Finset.mem_range.mp hi
      exact shell_osss l N ((i:ℝ)+1) (by linarith [Nat.cast_nonneg (α:=ℝ) i]) (by exact_mod_cast hi')
    _ = (2*influenceConstant l)*∑ z ∈ F, (∑ i ∈ Finset.range N, q z i)*p z := by
      rw [←Finset.mul_sum,Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro z hz
      simp only [Finset.sum_mul,Finset.mul_sum]
    _ ≤ (2*influenceConstant l)*∑ z ∈ F, (90*A)*p z := by
      gcongr with z
      exact averaged_shell_revealment l N z
    _ = _ := by rw [←Finset.mul_sum]; ring

theorem oneArm_void (l : ℝ≥0) (N : ℕ) (hN : 0<N) :
    Real.exp (-16*(l:ℝ)) ≤ (processLaw l).real {ω | ¬oneArm (N:ℝ) (sites ω)} := by
  let F := Mecke.cellBox 1
  have h : {ω : Sample | ∀ z ∈ F, (ω z).1=0} ⊆ {ω | ¬oneArm (N:ℝ) (sites ω)} := by
    intro ω hω ha
    obtain ⟨b,hb,x,y,hy,hx,hc⟩ := rawAttached_of_oneArm (by exact_mod_cast hN : 0<(N:ℝ)) ha
    obtain ⟨z,j,hj,hpos⟩ := x.property
    have hp : dist (0:Plane) (position z ((ω z).2 j)) ≤ 1 := hpos ▸ hx.le
    have hz : z∈F := Mecke.cellBox_of_near 1 z ((ω z).2 j) (by simpa only [Nat.cast_one] using hp)
    rw [hω z hz] at hj
    omega
  have H := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (μ := processLaw l) h)
  rw [PoissonPaths.empty_cells_probability,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity)] at H
  change _ ≤ (processLaw l {ω | ¬oneArm (N:ℝ) (sites ω)}).toReal
  convert H using 1
  rw [←Real.exp_nat_mul]
  norm_num [F]

theorem armPivotalSum_nonneg (l : ℝ≥0) (N : ℕ) : 0 ≤ armPivotalSum l N :=
  Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)

/-- The averaged shell exploration yields the standard finite-size differential
inequality. The finite pivotal sum is the actual right derivative. -/
theorem poisson_arm_sharpness_ineq (l b : ℝ≥0) (hlb : l≤b) (N : ℕ) (hN : 0<N) :
    (N:ℝ)*armProbability l N ≤ (180*(b:ℝ)*Real.exp (17*(b:ℝ))) *
      (∑ j ∈ Finset.range (N+1), armProbability l j) * armPivotalSum l N := by
  let A := ∑ j ∈ Finset.range (N+1), armProbability l j
  let D := armPivotalSum l N
  let V := (processLaw l).real {ω | ¬oneArm (N:ℝ) (sites ω)}
  have hA : 0≤A := Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)
  have hD : 0≤D := armPivotalSum_nonneg _ _
  have hP : 0≤armProbability l N := ENNReal.toReal_nonneg
  have h := averaged_osss l N
  have hfin : ∀ (t : ℕ), (∑ j ∈ Finset.range t, processLaw l {ω | oneArm (j:ℝ) (sites ω)})≠⊤ :=
    fun _ => ENNReal.sum_ne_top.mpr (fun _ _ => measure_ne_top _ _)
  have hfin' : (∑ z ∈ Mecke.cellBox (N+1), processLaw l (pivotal (oneArm (N:ℝ)) z))≠⊤ :=
    ENNReal.sum_ne_top.mpr (fun _ _ => measure_ne_top _ _)
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) (hfin _)) hfin') h
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofNat,
    ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _),influenceConstant,
    ENNReal.toReal_ofReal (by positivity : 0≤(l:ℝ)*Real.exp l)] at hr
  change (N:ℝ)*(armProbability l N*V) ≤ (180*((l:ℝ)*Real.exp l))*A*D at hr
  have hv : Real.exp (-16*(l:ℝ)) ≤ V := oneArm_void _ _ hN
  have e : Real.exp (16*(l:ℝ))*Real.exp (-16*(l:ℝ))=1 := by rw [←Real.exp_add]; ring_nf; simp
  have hbase : (N:ℝ)*armProbability l N ≤ Real.exp (16*(l:ℝ))*((180*((l:ℝ)*Real.exp l))*A*D) := by
    calc
      _ = Real.exp (16*(l:ℝ))*((N:ℝ)*(armProbability l N*Real.exp (-16*(l:ℝ)))) := by
        linear_combination -(N:ℝ)*armProbability l N * e
      _ ≤ Real.exp (16*(l:ℝ))*((N:ℝ)*(armProbability l N*V)) := by gcongr
      _ ≤ _ := by gcongr
  have hlb' : (l:ℝ)≤b := hlb
  have he : Real.exp (16*(l:ℝ))*Real.exp l = Real.exp (17*(l:ℝ)) := by
    rw [←Real.exp_add]; congr 1; ring
  calc
    _ ≤ _ := hbase
    _ = (180*(l:ℝ)*Real.exp (17*(l:ℝ)))*A*D := by rw [←he]; ring
    _ ≤ _ := by gcongr

end OMA.S_mo_128912.Sprinkling
end

section
/-! Finite events of the marked product law are Lipschitz in intensity. In
particular, the finite sum of add-one pivotal probabilities is continuous. -/
namespace OMA.S_mo_128912.Sprinkling
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

theorem finite_event_increment (l t : ℝ≥0) (S : Finset Cell) (E : Set Sample)
    (hm : MeasurableSet E) (hd : DependsOn (fun ω : Sample => ω∈E) (S : Set Cell)) :
    |(processLaw (l+t)).real E - (processLaw l).real E| ≤ (S.card:ℝ)*(t:ℝ) := by
  classical
  let U := ⋃ z∈S, {k : Counts | 1≤k z}
  let V := (univ : Set Sample) ×ˢ U
  let P := (processLaw l).prod (countLaw t)
  let A : Set (Sample × Counts) := Prod.fst ⁻¹' E
  let B := (fun p : Sample × Counts => raise p.1 p.2) ⁻¹' E
  have hU : countLaw t U ≤ (S.card:ℝ≥0∞)*(t:ℝ≥0∞) := by
    calc
      _ ≤ ∑ z ∈ S, countLaw t {k : Counts | 1≤k z} := measure_biUnion_finset_le _ _
      _ ≤ ∑ _z ∈ S, (t:ℝ≥0∞) := by
        apply Finset.sum_le_sum
        intro z hz
        have hp := measurePreserving_eval_infinitePi (fun _ : Cell => poissonMeasure t) z
        change countLaw t ((fun k : Counts => k z) ⁻¹' Ici 1) ≤ _
        rw [hp.measure_preimage measurableSet_Ici.nullMeasurableSet]
        simpa using PoissonPaths.poisson_tail_le t 1
      _ = _ := by simp [nsmul_eq_mul]
  have hV : P V ≤ (S.card:ℝ≥0∞)*(t:ℝ≥0∞) := by simpa [P,V,Measure.prod_prod] using hU
  have hcases (p : Sample×Counts) (hp : p ∉ V) : p∈A ↔ p∈B := by
    have hz (z : Cell) (h : z∈S) : p.2 z=0 := by
      by_contra he
      exact hp ⟨mem_univ _,mem_iUnion₂.mpr ⟨z,h,Nat.pos_of_ne_zero he⟩⟩
    exact Eq.to_iff (hd (x := p.1) (y := raise p.1 p.2) (fun i hi => by simp [raise,raiseCell,hz i hi]))
  have hA : P A = processLaw l E := (measurePreserving_fst (μ := processLaw l) (ν := countLaw t)).measure_preimage hm.nullMeasurableSet
  have hB : P B = processLaw (l+t) E := (raise_preserving l t).measure_preimage hm.nullMeasurableSet
  have bridge (X Y : Set (Sample×Counts)) (h : X ⊆ Y∪V) :
      (P X).toReal ≤ (P Y).toReal + (S.card:ℝ)*(t:ℝ) := by
    have hu := (measure_mono (μ := P) h).trans ((measure_union_le Y V).trans (add_le_add_right hV _))
    have hfin : (S.card:ℝ≥0∞)*(t:ℝ≥0∞)≠⊤ := ENNReal.mul_ne_top (by simp) ENNReal.coe_ne_top
    have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,hfin⟩) hu
    simpa only [ENNReal.toReal_add (measure_ne_top P Y) hfin,
      ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.coe_toReal] using ht
  have h1 := bridge A B (fun p hp => by by_cases H : p∈V; exact Or.inr H; exact Or.inl ((hcases p H).mp hp))
  have h2 := bridge B A (fun p hp => by by_cases H : p∈V; exact Or.inr H; exact Or.inl ((hcases p H).mpr hp))
  rw [hA,hB] at h1 h2
  change |(processLaw (l+t) E).toReal-(processLaw l E).toReal| ≤ _
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem finite_event_lipschitz (S : Finset Cell) (E : Set Sample) (hm : MeasurableSet E)
    (hd : DependsOn (fun ω : Sample => ω∈E) (S : Set Cell)) :
    LipschitzWith (S.card:ℝ≥0) (fun l : ℝ≥0 => (processLaw l).real E) := by
  apply LipschitzWith.of_dist_le_mul
  have bound (a b : ℝ≥0) (h : a≤b) :
      dist ((processLaw b).real E) ((processLaw a).real E) ≤ (S.card:ℝ)*dist b a := by
    have ht := finite_event_increment a (b-a) S E hm hd
    rw [add_tsub_cancel_of_le h,NNReal.coe_sub h] at ht
    simpa only [Real.dist_eq,NNReal.dist_eq,abs_of_nonneg (sub_nonneg.mpr (show (a:ℝ)≤b from h))] using ht
  intro a b
  rcases le_total b a with h|h
  · exact bound _ _ h
  · rw [dist_comm ((processLaw a).real E),dist_comm a b]
    exact bound _ _ h

theorem pivotal_depends {E : Set Plane → Prop} {S : Finset Cell}
    (hd : DependsOn (fun ω : Sample => E (sites ω)) (S : Set Cell)) (z : Cell) :
    DependsOn (fun ω : Sample => ω∈pivotal E z) (S : Set Cell) := by
  intro x y h
  have hr : E (sites (raiseOne z x)) = E (sites (raiseOne z y)) := by
    apply hd
    intro i hi
    by_cases hz : i=z
    · subst i
      simp [raiseOne,h z hi]
    · simp [raiseOne,Function.update_of_ne hz,h i hi]
  have hn : E (sites x) = E (sites y) := hd h
  change (E (sites (raiseOne z x)) ∧ ¬E (sites x)) = (E (sites (raiseOne z y)) ∧ ¬E (sites y))
  rw [hr,hn]

theorem continuous_armProbability (N : ℕ) : Continuous (fun l : ℝ≥0 => armProbability l N) :=
  (finite_event_lipschitz _ _ (measurableSet_oneArm _) (oneArm_dependsOn N)).continuous

theorem continuous_armPivotalSum (N : ℕ) : Continuous (fun l : ℝ≥0 => armPivotalSum l N) := by
  apply continuous_finsetSum
  intro z hz
  exact (finite_event_lipschitz _ _ (measurableSet_pivotal (measurableSet_oneArm _) z)
    (pivotal_depends (oneArm_dependsOn N) z)).continuous

end OMA.S_mo_128912.Sprinkling
end

section
/-! At every positive intensity the finite-window right derivative extends
to an ordinary two-sided derivative with the same finite add-one pivotal sum. -/
namespace OMA.S_mo_128912.Sprinkling
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

private theorem arm_secant_bounds (N : ℕ) {u v : ℝ} (hu : 0≤u) (huv : u<v) :
    Real.exp (-(v-u))^(Mecke.cellBox (N+1)).card * armPivotalSum u.toNNReal N ≤
      (armProbability v.toNNReal N - armProbability u.toNNReal N)/(v-u) ∧
    (armProbability v.toNNReal N - armProbability u.toNNReal N)/(v-u) ≤
      Real.exp (-(v-u))^(Mecke.cellBox (N+1)).card * armPivotalSum u.toNNReal N +
      ((Mecke.cellBox (N+1)).card:ℝ)^2*(v-u) := by
  have he : u.toNNReal+(v-u).toNNReal=v.toNNReal := by
    rw [←Real.toNNReal_add hu (sub_nonneg.mpr huv.le),add_sub_cancel]
  have hl := secant_pivotal_lower u.toNNReal (v-u) (sub_pos.mpr huv) (Mecke.cellBox (N+1))
    _ (measurableSet_oneArm (N:ℝ)) (fun _ _ h => oneArm_mono _ h)
  have hr := secant_pivotal_upper u.toNNReal (v-u) (sub_pos.mpr huv) (Mecke.cellBox (N+1))
    _ (measurableSet_oneArm (N:ℝ)) (oneArm_dependsOn N)
  rw [he] at hl hr
  exact ⟨hl,hr⟩

theorem hasDerivAt_armProbability (N : ℕ) {x : ℝ} (hx : 0<x) :
    HasDerivAt (fun l : ℝ => armProbability l.toNNReal N) (armPivotalSum x.toNNReal N) x := by
  rw [hasDerivAt_iff_tendsto_slope,slope_fun_def_field]
  let lo (y : ℝ) := Real.exp (-|y-x|)^(Mecke.cellBox (N+1)).card *
    armPivotalSum (min x y).toNNReal N
  let hi (y : ℝ) := lo y + ((Mecke.cellBox (N+1)).card:ℝ)^2*|y-x|
  have h0 : Continuous (fun y : ℝ => (min x y).toNNReal) := by fun_prop
  have hD : Continuous (fun y : ℝ => armPivotalSum (min x y).toNNReal N) :=
    (continuous_armPivotalSum N).comp h0
  have hlo : Continuous lo := by dsimp only [lo]; fun_prop
  have hhi : Continuous hi := by dsimp only [hi]; fun_prop
  have hvl : lo x=armPivotalSum x.toNNReal N := by simp [lo]
  have hvh : hi x=armPivotalSum x.toNNReal N := by simp [hi,hvl]
  have hh : ∀ᶠ y : ℝ in 𝓝[≠] x,
      lo y ≤ (armProbability y.toNNReal N-armProbability x.toNNReal N)/(y-x) ∧
      (armProbability y.toNNReal N-armProbability x.toNNReal N)/(y-x) ≤ hi y := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx)] with y hne hy
    have hn : y≠x := hne
    have hy' : 0<y := hy
    rcases lt_or_gt_of_ne hn with h|h
    · have hz : (armProbability y.toNNReal N-armProbability x.toNNReal N)/(y-x) =
          (armProbability x.toNNReal N-armProbability y.toNNReal N)/(x-y) := by
        rw [←neg_div_neg_eq]; congr 1 <;> ring
      rw [hz]
      simpa [hi,lo,min_eq_right h.le,abs_of_nonpos (sub_nonpos.mpr h.le),neg_sub] using
        arm_secant_bounds N hy'.le h
    · simpa [hi,lo,min_eq_left h.le,abs_of_nonneg (sub_nonneg.mpr h.le)] using
        arm_secant_bounds N hx.le h
  have Tl := (hlo.tendsto x).mono_left (nhdsWithin_le_nhds (s := {x}ᶜ))
  have Tu := (hhi.tendsto x).mono_left (nhdsWithin_le_nhds (s := {x}ᶜ))
  rw [hvl] at Tl
  rw [hvh] at Tu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' Tl Tu (hh.mono fun _ h => h.1) (hh.mono fun _ h => h.2)

/-- Direct real-variable interface for integrating the scale differential
inequality on compact positive intensity intervals. -/
theorem real_poisson_arm_sharpness_ineq {b x : ℝ} (hx : 0<x) (hxb : x≤b) (N : ℕ) (hN : 0<N) :
    (N:ℝ)*armProbability x.toNNReal N ≤ (180*b*Real.exp (17*b)) *
      (∑ j ∈ Finset.range (N+1), armProbability x.toNNReal j) *
        deriv (fun a : ℝ => armProbability a.toNNReal N) x := by
  rw [(hasDerivAt_armProbability N hx).deriv]
  simpa only [Real.coe_toNNReal _ (hx.le.trans hxb)] using
    poisson_arm_sharpness_ineq x.toNNReal b.toNNReal (Real.toNNReal_le_toNNReal hxb) N hN

end OMA.S_mo_128912.Sprinkling
end

section
/-! A continuum graph path contained in a union of small squares can be
shortened deterministically, regardless of the number of points in the squares. -/
namespace OMA.S_mo_128912.CoarseBlocks

open Set SimpleGraph

private lemma exists_level {V : Type*} {G : SimpleGraph V} (root : V) (j : ℕ)
    {a b : V} (w : G.Walk a b) (ha : G.dist root a ≤ j) (hb : j ≤ G.dist root b) :
    ∃ z ∈ w.support, G.dist root z = j := by
  induction w with
  | nil => exact ⟨_, by simp, le_antisymm ha hb⟩
  | @cons a c b h w ih =>
    by_cases h0 : G.dist root a = j
    · exact ⟨a, by simp, h0⟩
    have hc : G.dist root c ≤ j := by
      have := h.diff_dist_adj (u := root)
      omega
    obtain ⟨z,hz,hval⟩ := ih hc hb
    exact ⟨z, List.mem_cons_of_mem _ hz, hval⟩

/-- If the support of any walk is covered by m cliques, the global graph
distance of its endpoints is strictly smaller than 2m. -/
theorem dist_lt_twice_clique_cover {V I : Type*} {G : SimpleGraph V}
    (label : V → I) (hclique : ∀ u v, label u = label v → u = v ∨ G.Adj u v)
    {a b : V} (w : G.Walk a b) (F : Finset I) (hF : ∀ z ∈ w.support, label z ∈ F) :
    G.dist a b < 2*F.card := by
  classical
  let d := G.dist a b
  have ex (i : Fin (d / 2 + 1)) : ∃ z ∈ w.support, G.dist a z = 2*i.val := by
    apply exists_level a _ w (by simp)
    have := i.isLt
    change 2*i.val ≤ d
    omega
  choose z hs hd using ex
  let f : Fin (d/2+1) → F := fun i => ⟨label (z i), hF _ (hs i)⟩
  have inj : Function.Injective f := by
    intro i j h
    have he : label (z i) = label (z j) := congrArg Subtype.val h
    apply Fin.ext
    rcases hclique _ _ he with hv | hadj
    · have hlev := congrArg (G.dist a) hv
      rw [hd, hd] at hlev
      omega
    · have hlev := hadj.diff_dist_adj (u := a)
      rw [hd, hd] at hlev
      omega
  have hcard := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_fin, Fintype.card_coe] at hcard
  change d < 2*F.card
  omega

/-- Half-unit half-open square containing a point, indexed by pairs of integers. -/
noncomputable def halfCell (x : Plane) : Cell := (⌊2*x 0⌋, ⌊2*x 1⌋)

theorem dist_lt_one_of_halfCell_eq {x y : Plane} (h : halfCell x = halfCell y) :
    dist x y < 1 := by
  have h1 : ⌊2*x 0⌋ = ⌊2*y 0⌋ := congrArg Prod.fst h
  have h2 : ⌊2*x 1⌋ = ⌊2*y 1⌋ := congrArg Prod.snd h
  have coord {a b : ℝ} (hab : ⌊2*a⌋ = ⌊2*b⌋) : |a-b| < 1/2 := by
    have la := Int.floor_le (2*a)
    have ua := Int.lt_floor_add_one (2*a)
    have lb := Int.floor_le (2*b)
    have ub := Int.lt_floor_add_one (2*b)
    rw [← hab] at lb ub
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hx := coord h1
  have hy := coord h2
  have hs : dist x y ^ 2 = |x 0 - y 0| ^ 2 + |x 1 - y 1| ^ 2 := by
    simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq]
  have hxx := sq_lt_sq' (lt_of_lt_of_le (by norm_num : (-(1/2) : ℝ) < 0) (abs_nonneg _)) hx
  have hyy := sq_lt_sq' (lt_of_lt_of_le (by norm_num : (-(1/2) : ℝ) < 0) (abs_nonneg _)) hy
  nlinarith [dist_nonneg (x := x) (y := y)]

/-- The actual Gilbert hop count is at most twice the number of half-unit squares
covering a connecting walk, for every configuration and arbitrary endpoint. -/
theorem hops_lt_twice_halfCells {s : Set Plane} {x : Plane} (hx : x ∈ vertices s)
    (w : (gilbert s).Walk ⟨0, Set.mem_insert 0 s⟩ ⟨x,hx⟩)
    (F : Finset Cell) (hF : ∀ z ∈ w.support, halfCell z.val ∈ F) :
    hops s x < ((2*F.card : ℕ) : ℕ∞) := by
  let label (z : vertices s) := halfCell z.val
  have hclique (u v : vertices s) (h : label u = label v) : u = v ∨ (gilbert s).Adj u v := by
    by_cases he : u = v
    · exact Or.inl he
    · exact Or.inr ⟨he, dist_lt_one_of_halfCell_eq h⟩
  have hdist := dist_lt_twice_clique_cover label hclique w F hF
  classical
  simp only [hops, dif_pos hx]
  rw [← SimpleGraph.Reachable.coe_dist_eq_edist w.reachable]
  exact_mod_cast hdist

end OMA.S_mo_128912.CoarseBlocks
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace OMA.S_mo_128912

/-- The hop count used in the statement, set to zero when there is no path. -/
noncomputable def selectedHops (choose : Set Plane → Plane) (ω : Sample) : ℕ :=
  (hops (sites ω) (choose (sites ω))).toNat

theorem measurable_selectedHops (choose : Set Plane → Plane)
    (hc : Measurable (fun ω => choose (sites ω))) : Measurable (selectedHops choose) :=
  (measurable_of_countable ENat.toNat).comp (measurable_hops _ hc)

theorem selectedHops_eq_zero_off (choose : Set Plane → Plane) {ω : Sample}
    (hω : ω ∉ connectionEvent choose) : selectedHops choose ω = 0 := by
  have htop : hops (sites ω) (choose (sites ω)) = ⊤ := Classical.not_not.mp hω
  simp [selectedHops, htop]

/-- A geometric estimate on the unconditioned distance implies the conditional
moment requested in the statement, for every admissible choice. -/
theorem neighborMomentProperty_of_geometric (lam : ℝ≥0)
    (he : ∀ choose : Set Plane → Plane, Measurable (fun ω => choose (sites ω)) →
      (∀ᵐ ω ∂processLaw lam, DelaunayNeighbor (sites ω) (choose (sites ω))) →
      ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧
        ∀ n : ℕ, processLaw lam {ω | n ≤ selectedHops choose ω} ≤
          ENNReal.ofReal (C * q ^ n)) : neighborMomentProperty lam := by
  intro choose hc hd hp
  obtain ⟨C, q, hC, hq, hq', ht⟩ := he choose hc hd
  have hi := integrable_nat_pow_of_geometric_tail (selectedHops choose)
    (measurable_selectedHops choose hc) hC hq hq' ht 3
  refine ⟨1, by norm_num, ?_⟩
  change Integrable (fun ω => (selectedHops choose ω : ℝ) ^ ((2 : ℝ) + 1))
    (cond (processLaw lam) (connectionEvent choose))
  have heq : (2 : ℝ) + 1 = (3 : ℕ) := by norm_num
  simp only [heq, Real.rpow_natCast]
  exact (integrable_cond_iff_of_zero_off (measurableSet_connectionEvent choose hc) hp
    (fun ω hω => by simp [selectedHops_eq_zero_off choose hω])).2 hi

/-- A single measurable geometric choice with unbounded square times tail
excludes every conditional exponent strictly larger than two. -/
theorem not_neighborMomentProperty_of_unbounded_square_tail
    (lam : ℝ≥0) (choose : Set Plane → Plane)
    (hc : Measurable (fun ω => choose (sites ω)))
    (hd : ∀ᵐ ω ∂processLaw lam, DelaunayNeighbor (sites ω) (choose (sites ω)))
    (hp : 0 < processLaw lam (connectionEvent choose))
    (ht : ∀ B : ℝ, ∃ n : ℕ,
      B < (n : ℝ) ^ 2 * (processLaw lam).real {ω | n ≤ selectedHops choose ω}) :
    ¬ neighborMomentProperty lam := by
  intro h
  obtain ⟨ε, hε, hI⟩ := h choose hc hd hp
  change Integrable (fun ω => (selectedHops choose ω : ℝ) ^ (2 + ε))
    (cond (processLaw lam) (connectionEvent choose)) at hI
  have hI' := (integrable_cond_iff_of_zero_off (measurableSet_connectionEvent choose hc) hp
    (f := fun ω => (selectedHops choose ω : ℝ) ^ (2 + ε))
    (fun ω hω => by simp [selectedHops_eq_zero_off choose hω,
                           Real.zero_rpow (by linarith : 2 + ε ≠ 0)])).1 hI
  obtain ⟨n, hn⟩ := ht (∫ ω, (selectedHops choose ω : ℝ) ^ (2 + ε) ∂processLaw lam)
  exact (not_lt_of_ge (square_mul_tail_le_of_integrable (selectedHops choose)
    (measurable_selectedHops choose hc) (by linarith : (2 : ℝ) ≤ 2 + ε) hI' n)) hn

end OMA.S_mo_128912
end

section
/-! Euclidean cluster-radius tails control polynomial chemical-distance moments. -/
namespace OMA.S_mo_128912.Sprinkling

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

private theorem halfCell_in_box (N : ℕ) (x : Plane) (hx : dist 0 x ≤ (N : ℝ)) :
    CoarseBlocks.halfCell x ∈ Mecke.cellBox (2*N) := by
  have hc (i : Fin 2) : |x i| ≤ (N : ℝ) := by
    simpa [Real.dist_eq] using (PiLp.dist_apply_le (0 : Plane) x i).trans hx
  have h (i : Fin 2) : ⌊2*x i⌋ ∈ Finset.Icc (-((2*N : ℕ):ℤ)-1) ((2*N : ℕ):ℤ) := by
    obtain ⟨hl,hu⟩ := abs_le.mp (hc i)
    apply Finset.mem_Icc.mpr
    constructor
    · apply Int.le_floor.mpr
      push_cast
      linarith
    · apply Int.floor_le_iff.mpr
      push_cast
      linarith
  exact Finset.mem_product.mpr ⟨h 0,h 1⟩

/-- A shortest path with at least 2(4N+2)^2 edges forces the actual origin cluster
to reach Euclidean distance N. This holds pointwise, at every intensity. -/
theorem longHop_subset_oneArm (N : ℕ) :
    PoissonPaths.longHop (2*(4*N+2)^2) ⊆ {ω | oneArm (N : ℝ) (sites ω)} := by
  rintro ω ⟨x,hx⟩
  by_contra ha
  have hv : x ∈ vertices (sites ω) := by by_contra h; simp [hops,h] at hx
  have ht : hops (sites ω) x ≠ ⊤ := by intro h; simp [h] at hx
  have hc : (gilbert (sites ω)).Reachable ⟨0,Set.mem_insert _ _⟩ ⟨x,hv⟩ :=
    SimpleGraph.reachable_of_edist_ne_top (by simpa [hops,hv] using ht)
  obtain ⟨w⟩ := hc
  have hF (z : vertices (sites ω)) (hz : z ∈ w.support) :
      CoarseBlocks.halfCell z.val ∈ Mecke.cellBox (2*N) := by
    apply halfCell_in_box
    apply le_of_lt
    apply lt_of_not_ge
    intro hfar
    apply ha
    refine ⟨z.val,hfar,?_⟩
    simpa [hops,z.property] using SimpleGraph.edist_ne_top_iff_reachable.mpr (w.takeUntil z hz).reachable
  have hb := CoarseBlocks.hops_lt_twice_halfCells hv w (Mecke.cellBox (2*N)) hF
  rw [Mecke.card_cellBox] at hb
  have hcoef : 2*(2*(2*N)+2)^2 = 2*(4*N+2)^2 := by ring
  rw [hcoef] at hb
  have ht' : (hops (sites ω) x).toNat < 2*(4*N+2)^2 := by
    apply ENat.natCast_lt_natCast.mp
    rwa [ENat.natCast_toNat ht]
  omega

private def radiusScale (n : ℕ) : ℕ := n.sqrt/10

private theorem threshold_le_of_radiusScale {n m : ℕ} (hn : 0 < n) (hm : n ≤ radiusScale m) :
    2*(4*n+2)^2 ≤ m := by
  have h6 : 4*n+2 ≤ 6*n := by omega
  have h10 : 10*n ≤ m.sqrt := by unfold radiusScale at hm; omega
  calc
    _ ≤ 2*(6*n)^2 := by gcongr
    _ ≤ (10*n)^2 := by nlinarith [sq_nonneg (n : ℤ)]
    _ ≤ m.sqrt^2 := by gcongr
    _ ≤ m := Nat.sqrt_le' _

private theorem dominated_by_radiusScale (m : ℕ) :
    m ≤ (10*(radiusScale m+1))^2 := by
  have h : m.sqrt+1 ≤ 10*(radiusScale m+1) := by unfold radiusScale; omega
  exact (Nat.le_succ m).trans ((Nat.succ_le_succ_sqrt' m).trans (Nat.pow_le_pow_left h 2))

/-- A geometric Euclidean one-arm tail suffices for every integer power of the
chemical distance to every measurably selected point, also for intensities where
the independently proved small-intensity estimate is unavailable. -/
theorem integrable_hops_of_oneArm_tail (l : ℝ≥0) (Y : Sample → Plane) (hY : Measurable Y)
    {C q : ℝ} (hC : 0 ≤ C) (hq : 0 ≤ q) (hq' : q < 1)
    (htail : ∀ n : ℕ, processLaw l {ω | oneArm (n : ℝ) (sites ω)} ≤ ENNReal.ofReal (C*q^n))
    (k : ℕ) : Integrable (fun ω => ((hops (sites ω) (Y ω)).toNat : ℝ)^k) (processLaw l) := by
  let X := fun ω => (hops (sites ω) (Y ω)).toNat
  let Z := fun ω => radiusScale (X ω)
  have hX : Measurable X := (measurable_of_countable ENat.toNat).comp (measurable_hops Y hY)
  have hZ : Measurable Z := (measurable_of_countable radiusScale).comp hX
  have hz : ∀ n : ℕ, processLaw l {ω | n ≤ Z ω} ≤ ENNReal.ofReal (C*q^n) := by
    intro n
    refine (measure_mono (t := {ω | oneArm (n : ℝ) (sites ω)}) ?_).trans (htail n)
    intro ω h
    rcases n.eq_zero_or_pos with rfl|hn
    · refine ⟨0,by simp,?_⟩
      simp only [hops,show (0 : Plane) ∈ vertices (sites ω) from Set.mem_insert _ _,dif_pos]
      exact SimpleGraph.edist_ne_top_iff_reachable.mpr SimpleGraph.Reachable.rfl
    · exact longHop_subset_oneArm n ⟨Y ω,threshold_le_of_radiusScale hn h⟩
  have hI := integrable_nat_pow_of_geometric_tail Z hZ hC hq hq' hz (2*k)
  have hJ := (hI.add (integrable_const (μ := processLaw l) (1 : ℝ))).const_mul ((20:ℝ)^(2*k))
  change Integrable (fun ω => (X ω : ℝ)^k) (processLaw l)
  apply hJ.mono' (((measurable_of_countable (fun n : ℕ => (n:ℝ)^k)).comp hX).aestronglyMeasurable)
  filter_upwards with ω
  change ‖(X ω : ℝ)^k‖ ≤ 20^(2*k)*((Z ω : ℝ)^(2*k)+1)
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (X ω)) _)]
  have hdom : (X ω : ℝ) ≤ (10*((Z ω : ℝ)+1))^2 := by exact_mod_cast dominated_by_radiusScale (X ω)
  calc
    (X ω : ℝ)^k ≤ ((10*((Z ω : ℝ)+1))^2)^k := by gcongr
    _ = (10*((Z ω : ℝ)+1))^(2*k) := by rw [pow_mul]
    _ ≤ 20^(2*k)*((Z ω : ℝ)^(2*k)+1) := by
      by_cases h0 : Z ω = 0
      · simp only [h0,Nat.cast_zero,zero_add,mul_one]
        calc
          (10:ℝ)^(2*k) ≤ 20^(2*k) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
          _ ≤ _ := le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (by positivity))
      · have h1 : (1 : ℝ) ≤ Z ω := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
        calc
          _ ≤ (20*(Z ω : ℝ))^(2*k) := pow_le_pow_left₀ (by positivity) (by linarith) _
          _ = 20^(2*k)*(Z ω:ℝ)^(2*k) := mul_pow _ _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)

theorem neighborMomentProperty_of_oneArm_tail (l : ℝ≥0) {C q : ℝ}
    (hC : 0 ≤ C) (hq : 0 ≤ q) (hq' : q < 1)
    (htail : ∀ n : ℕ, processLaw l {ω | oneArm (n : ℝ) (sites ω)} ≤ ENNReal.ofReal (C*q^n)) :
    neighborMomentProperty l := by
  intro choose hc _ hp
  have hi := integrable_hops_of_oneArm_tail l (fun ω => choose (sites ω)) hc hC hq hq' htail 3
  refine ⟨1,by norm_num,?_⟩
  change Integrable (fun ω => (selectedHops choose ω : ℝ)^((2:ℝ)+1)) (cond (processLaw l) (connectionEvent choose))
  have he : (2:ℝ)+1 = (3:ℕ) := by norm_num
  simp only [he,Real.rpow_natCast]
  exact (integrable_cond_iff_of_zero_off (measurableSet_connectionEvent choose hc) hp
    (fun ω hω => by simp [selectedHops_eq_zero_off choose hω])).2 hi

end OMA.S_mo_128912.Sprinkling
end

section
/-! Apply finite-volume sharpness to the original process at intensities
below its own infinite-cluster threshold. -/

namespace OMA.S_mo_128912.Sprinkling

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

theorem arm_mono_intensity (n : ℕ) : Monotone (fun l : ℝ≥0 => armProbability l n) := by
  intro l b hl
  obtain ⟨u,rfl⟩ := exists_add_of_le hl
  exact ENNReal.toReal_mono (measure_ne_top _ _) (probability_increasing l u _ (measurableSet_oneArm n)
    (fun _ _ h => oneArm_mono _ h))

theorem arm_zero_radius (l : ℝ≥0) : armProbability l 0 = 1 := by
  have hA : {ω : Sample | oneArm ((0:ℕ):ℝ) (sites ω)} = univ := by
    apply eq_univ_of_forall
    intro ω
    refine ⟨0,by simp,?_⟩
    simp only [hops,show (0:Plane) ∈ vertices (sites ω) from mem_insert _ _,dif_pos]
    exact SimpleGraph.edist_ne_top_iff_reachable.mpr SimpleGraph.Reachable.rfl
  change (processLaw l).real {ω : Sample | oneArm ((0:ℕ):ℝ) (sites ω)} = 1
  rw [hA,probReal_univ]

theorem arm_probability_limit_zero {b : ℝ≥0} (hb : (b:ℝ≥0∞) < criticalIntensity) :
    Tendsto (armProbability b) atTop (𝓝 0) := by
  have ht := tendsto_oneArm_percolation b
  rw [percolation_null_of_lt_critical hb] at ht
  change Tendsto (fun n : ℕ => (processLaw b {ω | oneArm (n:ℝ) (sites ω)}).toReal) atTop (𝓝 0)
  simpa only [ENNReal.toReal_zero,Function.comp_def] using
    (ENNReal.tendsto_toReal (a := 0) ENNReal.zero_ne_top).comp ht

theorem subcritical_geometric
    (l : ℝ≥0) (hl : 0 < l) (hsub : (l:ℝ≥0∞) < criticalIntensity) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ n : ℕ,
      processLaw l {ω | oneArm (n:ℝ) (sites ω)} ≤ ENNReal.ofReal (q^n) := by
  obtain ⟨b,hlb,hbc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hsub
  have hlb' : (l:ℝ) < (b:ℝ) := by exact_mod_cast (ENNReal.coe_lt_coe.mp hlb)
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  let C := 180*(b:ℝ)*Real.exp (17*(b:ℝ))
  let f := fun (n : ℕ) (t : ℝ) => armProbability t.toNNReal n
  let df := fun (n : ℕ) (t : ℝ) => armPivotalSum t.toNNReal n
  have hh : SharpCalculus.Bounds f df (l:ℝ) (b:ℝ) C := by
    constructor
    · dsimp [C]; exact mul_pos (mul_pos (by norm_num) (hl'.trans hlb')) (Real.exp_pos _)
    · intro n t _
      exact ⟨measureReal_nonneg,measureReal_le_one⟩
    · intro n x _ y _ hxy
      exact arm_mono_intensity n (Real.toNNReal_mono hxy)
    · intro n t ht
      exact (hasDerivAt_armProbability n (hl'.trans_le ht.1)).continuousAt.continuousWithinAt
    · intro n t ht
      exact (hasDerivAt_armProbability n (hl'.trans_le ht.1)).hasDerivWithinAt
    · intro n hn t ht
      have h := poisson_arm_sharpness_ineq t.toNNReal b (by simpa using Real.toNNReal_mono ht.2.le) n hn
      rw [Finset.sum_range_succ',arm_zero_radius,add_comm] at h
      exact h
  have hb' : Tendsto (fun n => f n (b:ℝ)) atTop (𝓝 0) := by
    simpa [f] using arm_probability_limit_zero hbc
  obtain ⟨q,hq,hq',ht⟩ := SharpCalculus.geometric_of_vanishing hlb' hh hb'
  refine ⟨q,hq,hq',fun n => ?_⟩
  rw [← ENNReal.ofReal_toReal (measure_ne_top (processLaw l) _)]
  apply ENNReal.ofReal_le_ofReal
  simpa [f,armProbability,Measure.real] using ht n

/-- All positive intensities strictly below the critical intensity have
the conditional third moment for every admissible neighbor selection. -/
theorem subcritical_neighborMomentProperty (l : ℝ≥0) (hl : 0 < l)
    (hsub : (l:ℝ≥0∞) < criticalIntensity) : neighborMomentProperty l := by
  obtain ⟨q,hq,hq',ht⟩ := subcritical_geometric l hl hsub
  apply neighborMomentProperty_of_oneArm_tail l (C := 1) zero_le_one hq.le hq'
  simpa only [one_mul] using ht

end OMA.S_mo_128912.Sprinkling
end
theorem OMA.solution : OMA.R_mo_128912_R1_H2_R1.H2 := by
  intro lam hs hc
  have hl : 0 < lam := by
    by_contra! hn
    have he := le_antisymm hn (bot_le : (0:NNReal) ≤ lam)
    norm_num [he] at hs
  exact OMA.S_mo_128912.Sprinkling.subcritical_neighborMomentProperty lam hl hc
