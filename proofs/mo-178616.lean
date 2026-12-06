import OMAStatements.S_mo_178616
import Mathlib

namespace Mo178616

-- Fixed rational parameters for the 6-pole (p = 6, m = 3) counterexample
def aQ : Fin 3 → ℚ
  | 0 => -1
  | 1 => -6 / 5
  | 2 => -21 / 20

def b0Q : ℚ := 1

def rQ : ℚ := 1 / 100000

def x0Q : Fin 6 → ℚ
  | 0 => 1129458 / 1000000
  | 1 => 665523 / 1000000
  | 2 => 1575666 / 1000000
  | 3 => 421887 / 1000000
  | 4 => 1558737 / 1000000
  | 5 => 231868 / 1000000

def AQ_int : Fin 6 → Fin 6 → ℤ
  | 0, 0 => -847  | 0, 1 => -25   | 0, 2 => 37   | 0, 3 => 205  | 0, 4 => -1211 | 0, 5 => -230
  | 1, 0 => -1516 | 1, 1 => 521   | 1, 2 => 70   | 1, 3 => 396  | 1, 4 => -2315 | 1, 5 => 81
  | 2, 0 => -3104 | 2, 1 => -1136 | 2, 2 => -130 | 2, 3 => -702 | 2, 4 => -1254 | 2, 5 => -2069
  | 3, 0 => -2267 | 3, 1 => -415  | 3, 2 => 122  | 3, 3 => 202  | 3, 4 => -2678 | 3, 5 => -972
  | 4, 0 => -3108 | 4, 1 => -1023 | 4, 2 => -115 | 4, 3 => -619 | 4, 4 => -1442 | 4, 5 => -1996
  | 5, 0 => 2635  | 5, 1 => 878   | 5, 2 => 137  | 5, 3 => 702  | 5, 4 => 1028  | 5, 5 => 1706

def AQ (i j : Fin 6) : ℚ := (AQ_int i j : ℚ) / 50000

def aR (k : Fin 3) : ℝ := (aQ k : ℝ)
def x0R (i : Fin 6) : ℝ := (x0Q i : ℝ)
def rR : ℝ := (rQ : ℝ)
def AR (i j : Fin 6) : ℝ := (AQ i j : ℝ)

def Bbox : Set (Fin 6 → ℝ) := Metric.closedBall x0R rR

-- Building blocks over C for 3 conjugate pairs (a_k +- i u_k)
def mkC (re im : ℝ) : ℂ := ⟨re, im⟩

def sC (k : Fin 3) (u : Fin 3 → ℝ) : ℂ := (aR k : ℂ) + Complex.I * (u k : ℂ)
def sbC (k : Fin 3) (u : Fin 3 → ℝ) : ℂ := (aR k : ℂ) - Complex.I * (u k : ℂ)
def fC (k : Fin 3) (u : Fin 3 → ℝ) : ℂ := Complex.I * ((-4 * aR k : ℝ) : ℂ) * (u k : ℂ)
def wC (k : Fin 3) (u : Fin 3 → ℝ) : ℂ := sC k u * sC k u
def wbC (k : Fin 3) (u : Fin 3 → ℝ) : ℂ := sbC k u * sbC k u
def QC (k l : Fin 3) (u : Fin 3 → ℝ) : ℂ := (wC l u - wC k u) * (wbC l u - wC k u)

def other1 : Fin 3 → Fin 3
  | 0 => 1
  | 1 => 0
  | 2 => 0

def other2 : Fin 3 → Fin 3
  | 0 => 2
  | 1 => 2
  | 2 => 1

def GC (k : Fin 3) (u : Fin 3 → ℝ) : ℂ :=
  (sC k u * fC k u) * (QC k (other1 k) u * QC k (other2 k) u)

-- Partial derivative d(GC k)/d(u j)
def dsC (k j : Fin 3) : ℂ := if j = k then Complex.I else 0
def dsbC (k j : Fin 3) : ℂ := if j = k then -Complex.I else 0
def dfC (k j : Fin 3) : ℂ := if j = k then Complex.I * ((-4 * aR k : ℝ) : ℂ) else 0
def dwC (k j : Fin 3) (u : Fin 3 → ℝ) : ℂ := 2 * sC k u * dsC k j
def dwbC (k j : Fin 3) (u : Fin 3 → ℝ) : ℂ := 2 * sbC k u * dsbC k j

def dQC (k l j : Fin 3) (u : Fin 3 → ℝ) : ℂ :=
  (dwC l j u - dwC k j u) * (wbC l u - wC k u) +
  (wC l u - wC k u) * (dwbC l j u - dwC k j u)

def dGC (k j : Fin 3) (u : Fin 3 → ℝ) : ℂ :=
  (dsC k j * fC k u + sC k u * dfC k j) * (QC k (other1 k) u * QC k (other2 k) u) +
  (sC k u * fC k u) * (dQC k (other1 k) j u * QC k (other2 k) u +
    QC k (other1 k) u * dQC k (other2 k) j u)

def bVec (x : Fin 6 → ℝ) : Fin 3 → ℝ
  | 0 => 1
  | 1 => x 0
  | 2 => x 1

def cVec (x : Fin 6 → ℝ) : Fin 3 → ℝ
  | 0 => x 2
  | 1 => x 3
  | 2 => x 4

def Fpair (k : Fin 3) (x : Fin 6 → ℝ) : ℂ :=
  GC k (bVec x) - (x 5 : ℂ) * GC k (cVec x)

def F (x : Fin 6 → ℝ) : Fin 6 → ℝ
  | 0 => (Fpair 0 x).re
  | 1 => (Fpair 0 x).im
  | 2 => (Fpair 1 x).re
  | 3 => (Fpair 1 x).im
  | 4 => (Fpair 2 x).re
  | 5 => (Fpair 2 x).im

def dFpair (k : Fin 3) (j : Fin 6) (x : Fin 6 → ℝ) : ℂ :=
  match j with
  | 0 => dGC k 1 (bVec x)
  | 1 => dGC k 2 (bVec x)
  | 2 => (-(x 5 : ℂ)) * dGC k 0 (cVec x)
  | 3 => (-(x 5 : ℂ)) * dGC k 1 (cVec x)
  | 4 => (-(x 5 : ℂ)) * dGC k 2 (cVec x)
  | 5 => -(GC k (cVec x))

def JF (x : Fin 6 → ℝ) (i j : Fin 6) : ℝ :=
  match i with
  | 0 => (dFpair 0 j x).re
  | 1 => (dFpair 0 j x).im
  | 2 => (dFpair 1 j x).re
  | 3 => (dFpair 1 j x).im
  | 4 => (dFpair 2 j x).re
  | 5 => (dFpair 2 j x).im

def Tmap (x : Fin 6 → ℝ) (i : Fin 6) : ℝ :=
  x i - ∑ l : Fin 6, AR i l * F x l

def dTmap (x : Fin 6 → ℝ) (i j : Fin 6) : ℝ :=
  (if i = j then (1 : ℝ) else 0) - ∑ l : Fin 6, AR i l * JF x l j

-- Reflected pure-Int fixed-point interval/Lipschitz arithmetic (IBB, scale S = 10^10)
def S : ℤ := 10000000000
def SR : ℝ := (S : ℝ)

def iabs (n : ℤ) : ℤ := if n < 0 then -n else n

lemma iabs_cast (n : ℤ) : ((iabs n : ℤ) : ℝ) = |(n : ℝ)| := by
  unfold iabs
  split_ifs with h
  · have h' : (n : ℝ) < 0 := by exact_mod_cast h
    rw [Int.cast_neg, abs_of_neg h']
  · have h' : 0 ≤ (n : ℝ) := by exact_mod_cast (not_lt.mp h)
    rw [abs_of_nonneg h']

def cdiv10 (n : ℤ) : ℤ := -((-n) / 10)
def cdivR (n : ℤ) : ℤ := -((-n) / 100000)
def cdivS (n : ℤ) : ℤ := -((-n) / 10000000000)

lemma le_cdiv10 (n : ℤ) : (n : ℝ) / 10 ≤ (cdiv10 n : ℝ) := by
  have h : n ≤ 10 * cdiv10 n := by unfold cdiv10; omega
  have hr : (n : ℝ) ≤ 10 * (cdiv10 n : ℝ) := by exact_mod_cast h
  linarith

lemma le_cdivR (n : ℤ) : (n : ℝ) / 100000 ≤ (cdivR n : ℝ) := by
  have h : n ≤ 100000 * cdivR n := by unfold cdivR; omega
  have hr : (n : ℝ) ≤ 100000 * (cdivR n : ℝ) := by exact_mod_cast h
  linarith

lemma le_cdivS (n : ℤ) : (n : ℝ) / SR ≤ (cdivS n : ℝ) := by
  have h : n ≤ S * cdivS n := by unfold S cdivS; omega
  have hr : (n : ℝ) ≤ SR * (cdivS n : ℝ) := by unfold SR; exact_mod_cast h
  have hS : (0 : ℝ) < SR := by unfold SR S; norm_num
  rw [div_le_iff₀ hS]
  linarith

lemma edivS_sub (n : ℤ) : |(n : ℝ) / SR - ((n / S : ℤ) : ℝ)| ≤ 1 := by
  have h1 : (n / S) * S ≤ n := by unfold S; omega
  have h2 : n ≤ (n / S + 1) * S := by unfold S; omega
  have hr1 : ((n / S : ℤ) : ℝ) * SR ≤ (n : ℝ) := by unfold SR; exact_mod_cast h1
  have hr2 : (n : ℝ) ≤ (((n / S : ℤ) : ℝ) + 1) * SR := by unfold SR; exact_mod_cast h2
  have hS : (0 : ℝ) < SR := by unfold SR S; norm_num
  have hd1 : ((n / S : ℤ) : ℝ) ≤ (n : ℝ) / SR := (le_div_iff₀ hS).mpr hr1
  have hd2 : (n : ℝ) / SR ≤ ((n / S : ℤ) : ℝ) + 1 := (div_le_iff₀ hS).mpr hr2
  rw [abs_le]
  constructor <;> linarith

structure IBB where
  re : ℤ
  im : ℤ
  err : ℤ
  L : ℤ
  M : ℤ

def IBB.mkTight (re im err L : ℤ) : IBB :=
  let M := cdivS (10 * (iabs re + iabs im + err)) + cdivR L
  ⟨re, im, err, L, M⟩

def IBB.const (re im : ℤ) : IBB := IBB.mkTight re im 0 0

def x0S : Fin 6 → ℤ
  | 0 => 11294580000
  | 1 => 6655230000
  | 2 => 15756660000
  | 3 => 4218870000
  | 4 => 15587370000
  | 5 => 2318680000

def aS : Fin 3 → ℤ
  | 0 => -10000000000
  | 1 => -12000000000
  | 2 => -10500000000

def IBB.coord (j : Fin 6) : IBB := IBB.mkTight (x0S j) 0 0 10

def IBB.add (p q : IBB) : IBB :=
  IBB.mkTight (p.re + q.re) (p.im + q.im) (p.err + q.err) (p.L + q.L)

def IBB.sub (p q : IBB) : IBB :=
  IBB.mkTight (p.re - q.re) (p.im - q.im) (p.err + q.err) (p.L + q.L)

def IBB.neg (p : IBB) : IBB :=
  IBB.mkTight (-p.re) (-p.im) p.err p.L

def IBB.mul (p q : IBB) : IBB :=
  let re := (p.re * q.re - p.im * q.im) / S
  let im := (p.re * q.im + p.im * q.re) / S
  let err := cdiv10 (p.err * q.M) + cdivS ((iabs p.re + iabs p.im) * q.err) + 2
  let L := cdiv10 (p.L * q.M + p.M * q.L)
  IBB.mkTight re im err L

noncomputable def IBB.center (q : IBB) : ℂ := ⟨(q.re : ℝ) / SR, (q.im : ℝ) / SR⟩

def IBB.Valid (f : (Fin 6 → ℝ) → ℂ) (q : IBB) : Prop :=
  ‖f x0R - q.center‖ ≤ (q.err : ℝ) / SR ∧
  (∀ z ∈ Bbox, ‖f z - f x0R‖ ≤ ((q.L : ℝ) / 10) * rR) ∧
  (∀ z ∈ Bbox, ‖f z‖ ≤ (q.M : ℝ) / 10)

lemma norm_complex_le_abs_add (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := by
  simpa using Complex.norm_le_abs_re_add_abs_im z

lemma ibb_mkTight_valid {f : (Fin 6 → ℝ) → ℂ} {re im err L : ℤ}
    (h0 : ‖f x0R - (⟨(re : ℝ) / SR, (im : ℝ) / SR⟩ : ℂ)‖ ≤ (err : ℝ) / SR)
    (hL : ∀ z ∈ Bbox, ‖f z - f x0R‖ ≤ ((L : ℝ) / 10) * rR) :
    IBB.Valid f (IBB.mkTight re im err L) := by
  refine ⟨h0, hL, fun z hz => ?_⟩
  have hSpos : (0 : ℝ) < SR := by unfold SR S; norm_num
  have htri1 : ‖f z‖ ≤ ‖f x0R‖ + ‖f z - f x0R‖ := by
    have : f z = f x0R + (f z - f x0R) := by ring
    conv_lhs => rw [this]
    exact norm_add_le _ _
  have htri2 : ‖f x0R‖ ≤ ‖(⟨(re : ℝ) / SR, (im : ℝ) / SR⟩ : ℂ)‖ +
      ‖f x0R - (⟨(re : ℝ) / SR, (im : ℝ) / SR⟩ : ℂ)‖ := by
    have : f x0R = (⟨(re : ℝ) / SR, (im : ℝ) / SR⟩ : ℂ) +
        (f x0R - (⟨(re : ℝ) / SR, (im : ℝ) / SR⟩ : ℂ)) := by ring
    conv_lhs => rw [this]
    exact norm_add_le _ _
  have hcen : ‖(⟨(re : ℝ) / SR, (im : ℝ) / SR⟩ : ℂ)‖ ≤ |(re : ℝ)| / SR + |(im : ℝ)| / SR := by
    have h := norm_complex_le_abs_add (⟨(re : ℝ) / SR, (im : ℝ) / SR⟩ : ℂ)
    simpa [abs_div, abs_of_pos hSpos] using h
  have hM1 : ((10 * (iabs re + iabs im + err) : ℤ) : ℝ) / SR ≤
      (cdivS (10 * (iabs re + iabs im + err)) : ℝ) := le_cdivS _
  have hM2 : (L : ℝ) / 100000 ≤ (cdivR L : ℝ) := le_cdivR L
  have hcast1 : ((10 * (iabs re + iabs im + err) : ℤ) : ℝ) =
      10 * (|(re : ℝ)| + |(im : ℝ)| + (err : ℝ)) := by
    push_cast [iabs_cast]; ring
  rw [hcast1] at hM1
  have hrdef : rR = 1 / 100000 := by unfold rR rQ; norm_num
  have hLz := hL z hz
  rw [hrdef] at hLz
  change ‖f z‖ ≤ ((cdivS (10 * (iabs re + iabs im + err)) + cdivR L : ℤ) : ℝ) / 10
  push_cast
  have hstep1 : |(re : ℝ)| / SR + |(im : ℝ)| / SR + (err : ℝ) / SR ≤
      (cdivS (10 * (iabs re + iabs im + err)) : ℝ) / 10 := by
    have : 10 * (|(re : ℝ)| / SR + |(im : ℝ)| / SR + (err : ℝ) / SR) =
        10 * (|(re : ℝ)| + |(im : ℝ)| + (err : ℝ)) / SR := by ring
    linarith
  have hstep2 : (L : ℝ) / 10 * (1 / 100000) ≤ (cdivR L : ℝ) / 10 := by linarith
  linarith

lemma ibb_const_valid (re im : ℤ) :
    IBB.Valid (fun _ => (⟨(re : ℝ) / SR, (im : ℝ) / SR⟩ : ℂ)) (IBB.const re im) :=
  ibb_mkTight_valid (by simp) (fun _ _ => by simp)

lemma ibb_coord_valid (j : Fin 6) :
    IBB.Valid (fun z => (z j : ℂ)) (IBB.coord j) := by
  have hx0j : x0R j = (x0S j : ℝ) / SR := by
    fin_cases j <;> simp [x0R, x0Q, x0S, SR, S] <;> norm_num
  refine ibb_mkTight_valid ?_ ?_
  · have hEq : (x0R j : ℂ) = (⟨(x0S j : ℝ) / SR, ((0 : ℤ) : ℝ) / SR⟩ : ℂ) := by
      apply Complex.ext <;> simp [hx0j]
    rw [hEq, sub_self, norm_zero]
    simp
  · intro z hz
    have hdist : dist z x0R ≤ rR := Metric.mem_closedBall.mp hz
    have hcomp : dist (z j) (x0R j) ≤ rR := le_trans (dist_le_pi_dist z x0R j) hdist
    rw [Real.dist_eq] at hcomp
    have hnorm : ‖(z j : ℂ) - (x0R j : ℂ)‖ = |z j - x0R j| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    simpa using hcomp

lemma ibb_add_valid {f g : (Fin 6 → ℝ) → ℂ} {p q : IBB}
    (hp : IBB.Valid f p) (hq : IBB.Valid g q) :
    IBB.Valid (fun z => f z + g z) (IBB.add p q) := by
  refine ibb_mkTight_valid ?_ ?_
  · have hcen : (⟨((p.re + q.re : ℤ) : ℝ) / SR, ((p.im + q.im : ℤ) : ℝ) / SR⟩ : ℂ) =
        p.center + q.center := by
      apply Complex.ext <;> simp [IBB.center, add_div]
    rw [hcen]
    have hsub : f x0R + g x0R - (p.center + q.center) = (f x0R - p.center) + (g x0R - q.center) := by ring
    rw [hsub]
    calc ‖(f x0R - p.center) + (g x0R - q.center)‖
        ≤ ‖f x0R - p.center‖ + ‖g x0R - q.center‖ := norm_add_le _ _
      _ ≤ (p.err : ℝ) / SR + (q.err : ℝ) / SR := add_le_add hp.1 hq.1
      _ = ((p.err + q.err : ℤ) : ℝ) / SR := by push_cast; ring
  · intro z hz
    have hsub : f z + g z - (f x0R + g x0R) = (f z - f x0R) + (g z - g x0R) := by ring
    rw [hsub]
    calc ‖(f z - f x0R) + (g z - g x0R)‖
        ≤ ‖f z - f x0R‖ + ‖g z - g x0R‖ := norm_add_le _ _
      _ ≤ ((p.L : ℝ) / 10) * rR + ((q.L : ℝ) / 10) * rR := add_le_add (hp.2.1 z hz) (hq.2.1 z hz)
      _ = (((p.L + q.L : ℤ) : ℝ) / 10) * rR := by push_cast; ring

lemma ibb_sub_valid {f g : (Fin 6 → ℝ) → ℂ} {p q : IBB}
    (hp : IBB.Valid f p) (hq : IBB.Valid g q) :
    IBB.Valid (fun z => f z - g z) (IBB.sub p q) := by
  refine ibb_mkTight_valid ?_ ?_
  · have hcen : (⟨((p.re - q.re : ℤ) : ℝ) / SR, ((p.im - q.im : ℤ) : ℝ) / SR⟩ : ℂ) =
        p.center - q.center := by
      apply Complex.ext <;> simp [IBB.center, sub_div]
    rw [hcen]
    have hsub : f x0R - g x0R - (p.center - q.center) = (f x0R - p.center) - (g x0R - q.center) := by ring
    rw [hsub]
    calc ‖(f x0R - p.center) - (g x0R - q.center)‖
        ≤ ‖f x0R - p.center‖ + ‖g x0R - q.center‖ := norm_sub_le _ _
      _ ≤ (p.err : ℝ) / SR + (q.err : ℝ) / SR := add_le_add hp.1 hq.1
      _ = ((p.err + q.err : ℤ) : ℝ) / SR := by push_cast; ring
  · intro z hz
    have hsub : f z - g z - (f x0R - g x0R) = (f z - f x0R) - (g z - g x0R) := by ring
    rw [hsub]
    calc ‖(f z - f x0R) - (g z - g x0R)‖
        ≤ ‖f z - f x0R‖ + ‖g z - g x0R‖ := norm_sub_le _ _
      _ ≤ ((p.L : ℝ) / 10) * rR + ((q.L : ℝ) / 10) * rR := add_le_add (hp.2.1 z hz) (hq.2.1 z hz)
      _ = (((p.L + q.L : ℤ) : ℝ) / 10) * rR := by push_cast; ring

lemma ibb_neg_valid {f : (Fin 6 → ℝ) → ℂ} {p : IBB} (hp : IBB.Valid f p) :
    IBB.Valid (fun z => -(f z)) (IBB.neg p) := by
  refine ibb_mkTight_valid ?_ ?_
  · have hcen : (⟨((-p.re : ℤ) : ℝ) / SR, ((-p.im : ℤ) : ℝ) / SR⟩ : ℂ) = -p.center := by
      apply Complex.ext <;> simp [IBB.center, neg_div]
    rw [hcen]
    have hsub : -f x0R - -p.center = -(f x0R - p.center) := by ring
    rw [hsub, norm_neg]
    exact hp.1
  · intro z hz
    have hsub : -f z - -f x0R = -(f z - f x0R) := by ring
    rw [hsub, norm_neg]
    exact hp.2.1 z hz

lemma ibb_mul_valid {f g : (Fin 6 → ℝ) → ℂ} {p q : IBB}
    (hp : IBB.Valid f p) (hq : IBB.Valid g q) :
    IBB.Valid (fun z => f z * g z) (IBB.mul p q) := by
  have hx0B : x0R ∈ Bbox := Metric.mem_closedBall_self (by unfold rR rQ; norm_num)
  have hSpos : (0 : ℝ) < SR := by unfold SR S; norm_num
  have hrpos : (0 : ℝ) ≤ rR := by unfold rR rQ; norm_num
  refine ibb_mkTight_valid ?_ ?_
  · let re_raw : ℤ := p.re * q.re - p.im * q.im
    let im_raw : ℤ := p.re * q.im + p.im * q.re
    let v : ℂ := ⟨((re_raw / S : ℤ) : ℝ) / SR, ((im_raw / S : ℤ) : ℝ) / SR⟩
    change ‖f x0R * g x0R - v‖ ≤
      ((cdiv10 (p.err * q.M) + cdivS ((iabs p.re + iabs p.im) * q.err) + 2 : ℤ) : ℝ) / SR
    have hsplit : f x0R * g x0R - v =
        (f x0R - p.center) * g x0R + p.center * (g x0R - q.center) + (p.center * q.center - v) := by
      ring
    rw [hsplit]
    have h1 : ‖(f x0R - p.center) * g x0R‖ ≤ (cdiv10 (p.err * q.M) : ℝ) / SR := by
      rw [norm_mul]
      have ha := hp.1
      have hb := hq.2.2 x0R hx0B
      have hmul : ‖f x0R - p.center‖ * ‖g x0R‖ ≤ ((p.err : ℝ) / SR) * ((q.M : ℝ) / 10) :=
        mul_le_mul ha hb (norm_nonneg _) (le_trans (norm_nonneg _) ha)
      have hc := le_cdiv10 (p.err * q.M)
      have heq : ((p.err : ℝ) / SR) * ((q.M : ℝ) / 10) = (((p.err * q.M : ℤ) : ℝ) / 10) / SR := by
        push_cast; ring
      rw [heq] at hmul
      exact le_trans hmul (div_le_div_of_nonneg_right hc (le_of_lt hSpos))
    have h2 : ‖p.center * (g x0R - q.center)‖ ≤ (cdivS ((iabs p.re + iabs p.im) * q.err) : ℝ) / SR := by
      rw [norm_mul]
      have ha : ‖p.center‖ ≤ (|(p.re : ℝ)| + |(p.im : ℝ)|) / SR := by
        have h := norm_complex_le_abs_add p.center
        simp only [IBB.center, abs_div, abs_of_pos hSpos] at h
        change ‖(⟨(p.re : ℝ) / SR, (p.im : ℝ) / SR⟩ : ℂ)‖ ≤ _
        rw [add_div]
        exact h
      have hb := hq.1
      have hmul : ‖p.center‖ * ‖g x0R - q.center‖ ≤
          ((|(p.re : ℝ)| + |(p.im : ℝ)|) / SR) * ((q.err : ℝ) / SR) :=
        mul_le_mul ha hb (norm_nonneg _) (le_trans (norm_nonneg _) ha)
      have hc := le_cdivS ((iabs p.re + iabs p.im) * q.err)
      have heq : ((|(p.re : ℝ)| + |(p.im : ℝ)|) / SR) * ((q.err : ℝ) / SR) =
          ((((iabs p.re + iabs p.im) * q.err : ℤ) : ℝ) / SR) / SR := by
        push_cast [iabs_cast]; ring
      rw [heq] at hmul
      exact le_trans hmul (div_le_div_of_nonneg_right hc (le_of_lt hSpos))
    have h3 : ‖p.center * q.center - v‖ ≤ 2 / SR := by
      have hre : |(p.center * q.center - v).re| ≤ 1 / SR := by
        have hEq : (p.center * q.center - v).re = ((re_raw : ℝ) / SR - ((re_raw / S : ℤ) : ℝ)) / SR := by
          simp only [Complex.sub_re, Complex.mul_re, IBB.center, v, re_raw]
          push_cast; ring
        rw [hEq, abs_div, abs_of_pos hSpos]
        exact div_le_div_of_nonneg_right (edivS_sub re_raw) (le_of_lt hSpos)
      have him : |(p.center * q.center - v).im| ≤ 1 / SR := by
        have hEq : (p.center * q.center - v).im = ((im_raw : ℝ) / SR - ((im_raw / S : ℤ) : ℝ)) / SR := by
          simp only [Complex.sub_im, Complex.mul_im, IBB.center, v, im_raw]
          push_cast; ring
        rw [hEq, abs_div, abs_of_pos hSpos]
        exact div_le_div_of_nonneg_right (edivS_sub im_raw) (le_of_lt hSpos)
      have h := norm_complex_le_abs_add (p.center * q.center - v)
      have h2s : 1 / SR + 1 / SR = 2 / SR := by ring
      linarith
    have htri : ‖(f x0R - p.center) * g x0R + p.center * (g x0R - q.center) + (p.center * q.center - v)‖ ≤
        ‖(f x0R - p.center) * g x0R‖ + ‖p.center * (g x0R - q.center)‖ + ‖p.center * q.center - v‖ :=
      le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) (le_refl _))
    push_cast
    rw [add_div, add_div]
    linarith
  · intro z hz
    have hsub : f z * g z - f x0R * g x0R = (f z - f x0R) * g z + f x0R * (g z - g x0R) := by ring
    rw [hsub]
    have h1 := hp.2.1 z hz
    have h2 := hq.2.2 z hz
    have h3 := hp.2.2 x0R hx0B
    have h4 := hq.2.1 z hz
    have hmul : ‖(f z - f x0R) * g z + f x0R * (g z - g x0R)‖ ≤
        (((p.L : ℝ) / 10) * rR) * ((q.M : ℝ) / 10) + ((p.M : ℝ) / 10) * (((q.L : ℝ) / 10) * rR) := by
      refine le_trans (norm_add_le _ _) ?_
      rw [norm_mul, norm_mul]
      exact add_le_add
        (mul_le_mul h1 h2 (norm_nonneg _) (le_trans (norm_nonneg _) h1))
        (mul_le_mul h3 h4 (norm_nonneg _) (le_trans (norm_nonneg _) h3))
    have hc := le_cdiv10 (p.L * q.M + p.M * q.L)
    have hrew : (((p.L : ℝ) / 10) * rR) * ((q.M : ℝ) / 10) + ((p.M : ℝ) / 10) * (((q.L : ℝ) / 10) * rR) =
        ((((p.L * q.M + p.M * q.L : ℤ) : ℝ) / 10) / 10) * rR := by
      push_cast; ring
    rw [hrew] at hmul
    exact le_trans hmul (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc (by norm_num)) hrpos)

-- Computable IBB evaluation (let-bound for instant kernel rfl!)
def bVecI : Fin 3 → IBB
  | 0 => IBB.const S 0
  | 1 => IBB.coord 0
  | 2 => IBB.coord 1

def cVecI : Fin 3 → IBB
  | 0 => IBB.coord 2
  | 1 => IBB.coord 3
  | 2 => IBB.coord 4

def sI (u : Fin 3 → IBB) (k : Fin 3) : IBB :=
  IBB.add (IBB.const (aS k) 0) (IBB.mul (IBB.const 0 S) (u k))

def sbI (u : Fin 3 → IBB) (k : Fin 3) : IBB :=
  IBB.sub (IBB.const (aS k) 0) (IBB.mul (IBB.const 0 S) (u k))

def fI (u : Fin 3 → IBB) (k : Fin 3) : IBB :=
  IBB.mul (IBB.mul (IBB.const 0 S) (IBB.const (-4 * aS k) 0)) (u k)

def wI (u : Fin 3 → IBB) (k : Fin 3) : IBB := IBB.mul (sI u k) (sI u k)
def wbI (u : Fin 3 → IBB) (k : Fin 3) : IBB := IBB.mul (sbI u k) (sbI u k)

def QI (u : Fin 3 → IBB) (k l : Fin 3) : IBB :=
  IBB.mul (IBB.sub (wI u l) (wI u k)) (IBB.sub (wbI u l) (wI u k))

def GI (u : Fin 3 → IBB) (k : Fin 3) : IBB :=
  IBB.mul (IBB.mul (sI u k) (fI u k)) (IBB.mul (QI u k (other1 k)) (QI u k (other2 k)))

def dsI (k j : Fin 3) : IBB := if j = k then IBB.const 0 S else IBB.const 0 0
def dsbI (k j : Fin 3) : IBB := if j = k then IBB.const 0 (-S) else IBB.const 0 0
def dfI (k j : Fin 3) : IBB :=
  if j = k then IBB.mul (IBB.const 0 S) (IBB.const (-4 * aS k) 0) else IBB.const 0 0

def dwI (u : Fin 3 → IBB) (k j : Fin 3) : IBB :=
  IBB.mul (IBB.mul (IBB.const (2 * S) 0) (sI u k)) (dsI k j)

def dwbI (u : Fin 3 → IBB) (k j : Fin 3) : IBB :=
  IBB.mul (IBB.mul (IBB.const (2 * S) 0) (sbI u k)) (dsbI k j)

def dQI (u : Fin 3 → IBB) (k l j : Fin 3) : IBB :=
  IBB.add
    (IBB.mul (IBB.sub (dwI u l j) (dwI u k j)) (IBB.sub (wbI u l) (wI u k)))
    (IBB.mul (IBB.sub (wI u l) (wI u k)) (IBB.sub (dwbI u l j) (dwI u k j)))

def dGI (u : Fin 3 → IBB) (k j : Fin 3) : IBB :=
  IBB.add
    (IBB.mul (IBB.add (IBB.mul (dsI k j) (fI u k)) (IBB.mul (sI u k) (dfI k j)))
      (IBB.mul (QI u k (other1 k)) (QI u k (other2 k))))
    (IBB.mul (IBB.mul (sI u k) (fI u k))
      (IBB.add (IBB.mul (dQI u k (other1 k) j) (QI u k (other2 k)))
        (IBB.mul (QI u k (other1 k)) (dQI u k (other2 k) j))))

def FpairI (k : Fin 3) : IBB :=
  IBB.sub (GI bVecI k) (IBB.mul (IBB.coord 5) (GI cVecI k))

def dFpairI (k : Fin 3) (j : Fin 6) : IBB :=
  match j with
  | 0 => dGI bVecI k 1
  | 1 => dGI bVecI k 2
  | 2 => IBB.mul (IBB.neg (IBB.coord 5)) (dGI cVecI k 0)
  | 3 => IBB.mul (IBB.neg (IBB.coord 5)) (dGI cVecI k 1)
  | 4 => IBB.mul (IBB.neg (IBB.coord 5)) (dGI cVecI k 2)
  | 5 => IBB.neg (GI cVecI k)

-- Soundness of IBB evaluators
lemma valid_I : IBB.Valid (fun _ => Complex.I) (IBB.const 0 S) := by
  have h : (fun (_ : Fin 6 → ℝ) => (⟨((0 : ℤ) : ℝ) / SR, (S : ℝ) / SR⟩ : ℂ)) = fun _ => Complex.I :=
    funext fun _ => Complex.ext (by simp) (by unfold SR S; norm_num)
  exact h ▸ ibb_const_valid 0 S

lemma valid_negI : IBB.Valid (fun _ => -Complex.I) (IBB.const 0 (-S)) := by
  have h : (fun (_ : Fin 6 → ℝ) => (⟨((0 : ℤ) : ℝ) / SR, ((-S : ℤ) : ℝ) / SR⟩ : ℂ)) =
      fun _ => -Complex.I :=
    funext fun _ => Complex.ext (by simp) (by unfold SR S; norm_num)
  exact h ▸ ibb_const_valid 0 (-S)

lemma valid_zero : IBB.Valid (fun _ => (0 : ℂ)) (IBB.const 0 0) := by
  have h : (fun (_ : Fin 6 → ℝ) => (⟨((0 : ℤ) : ℝ) / SR, ((0 : ℤ) : ℝ) / SR⟩ : ℂ)) = fun _ => 0 :=
    funext fun _ => Complex.ext (by simp) (by simp)
  exact h ▸ ibb_const_valid 0 0

lemma valid_one : IBB.Valid (fun _ => (1 : ℂ)) (IBB.const S 0) := by
  have h : (fun (_ : Fin 6 → ℝ) => (⟨(S : ℝ) / SR, ((0 : ℤ) : ℝ) / SR⟩ : ℂ)) = fun _ => 1 :=
    funext fun _ => Complex.ext (by unfold SR S; norm_num) (by simp)
  exact h ▸ ibb_const_valid S 0

lemma valid_two : IBB.Valid (fun _ => (2 : ℂ)) (IBB.const (2 * S) 0) := by
  have h : (fun (_ : Fin 6 → ℝ) => (⟨((2 * S : ℤ) : ℝ) / SR, ((0 : ℤ) : ℝ) / SR⟩ : ℂ)) =
      fun _ => 2 :=
    funext fun _ => Complex.ext (by unfold SR S; norm_num) (by simp)
  exact h ▸ ibb_const_valid (2 * S) 0

lemma valid_aS (k : Fin 3) : IBB.Valid (fun _ => (aR k : ℂ)) (IBB.const (aS k) 0) := by
  have hk : aR k = (aS k : ℝ) / SR := by
    fin_cases k <;> simp [aR, aQ, aS, SR, S] <;> norm_num
  have h : (fun (_ : Fin 6 → ℝ) => (⟨(aS k : ℝ) / SR, ((0 : ℤ) : ℝ) / SR⟩ : ℂ)) =
      fun _ => (aR k : ℂ) :=
    funext fun _ => Complex.ext (by simp [hk]) (by simp)
  exact h ▸ ibb_const_valid (aS k) 0

lemma valid_m4aS (k : Fin 3) :
    IBB.Valid (fun _ => ((-4 * aR k : ℝ) : ℂ)) (IBB.const (-4 * aS k) 0) := by
  have hk : -4 * aR k = ((-4 * aS k : ℤ) : ℝ) / SR := by
    fin_cases k <;> simp [aR, aQ, aS, SR, S] <;> norm_num
  have h : (fun (_ : Fin 6 → ℝ) => (⟨((-4 * aS k : ℤ) : ℝ) / SR, ((0 : ℤ) : ℝ) / SR⟩ : ℂ)) =
      fun _ => ((-4 * aR k : ℝ) : ℂ) :=
    funext fun _ => Complex.ext (by simp [hk]) (by simp)
  exact h ▸ ibb_const_valid (-4 * aS k) 0

lemma valid_bVecI (k : Fin 3) : IBB.Valid (fun z => (bVec z k : ℂ)) (bVecI k) := by
  fin_cases k
  · simpa [bVec, bVecI] using valid_one
  · exact ibb_coord_valid 0
  · exact ibb_coord_valid 1

lemma valid_cVecI (k : Fin 3) : IBB.Valid (fun z => (cVec z k : ℂ)) (cVecI k) := by
  fin_cases k
  · exact ibb_coord_valid 2
  · exact ibb_coord_valid 3
  · exact ibb_coord_valid 4

lemma valid_sI {u : (Fin 6 → ℝ) → Fin 3 → ℝ} {uI : Fin 3 → IBB}
    (hu : ∀ k, IBB.Valid (fun z => (u z k : ℂ)) (uI k)) (k : Fin 3) :
    IBB.Valid (fun z => sC k (u z)) (sI uI k) :=
  ibb_add_valid (valid_aS k) (ibb_mul_valid valid_I (hu k))

lemma valid_sbI {u : (Fin 6 → ℝ) → Fin 3 → ℝ} {uI : Fin 3 → IBB}
    (hu : ∀ k, IBB.Valid (fun z => (u z k : ℂ)) (uI k)) (k : Fin 3) :
    IBB.Valid (fun z => sbC k (u z)) (sbI uI k) :=
  ibb_sub_valid (valid_aS k) (ibb_mul_valid valid_I (hu k))

lemma valid_fI {u : (Fin 6 → ℝ) → Fin 3 → ℝ} {uI : Fin 3 → IBB}
    (hu : ∀ k, IBB.Valid (fun z => (u z k : ℂ)) (uI k)) (k : Fin 3) :
    IBB.Valid (fun z => fC k (u z)) (fI uI k) :=
  ibb_mul_valid (ibb_mul_valid valid_I (valid_m4aS k)) (hu k)

lemma valid_wI {u : (Fin 6 → ℝ) → Fin 3 → ℝ} {uI : Fin 3 → IBB}
    (hu : ∀ k, IBB.Valid (fun z => (u z k : ℂ)) (uI k)) (k : Fin 3) :
    IBB.Valid (fun z => wC k (u z)) (wI uI k) :=
  ibb_mul_valid (valid_sI hu k) (valid_sI hu k)

lemma valid_wbI {u : (Fin 6 → ℝ) → Fin 3 → ℝ} {uI : Fin 3 → IBB}
    (hu : ∀ k, IBB.Valid (fun z => (u z k : ℂ)) (uI k)) (k : Fin 3) :
    IBB.Valid (fun z => wbC k (u z)) (wbI uI k) :=
  ibb_mul_valid (valid_sbI hu k) (valid_sbI hu k)

lemma valid_QI {u : (Fin 6 → ℝ) → Fin 3 → ℝ} {uI : Fin 3 → IBB}
    (hu : ∀ k, IBB.Valid (fun z => (u z k : ℂ)) (uI k)) (k l : Fin 3) :
    IBB.Valid (fun z => QC k l (u z)) (QI uI k l) :=
  ibb_mul_valid (ibb_sub_valid (valid_wI hu l) (valid_wI hu k))
    (ibb_sub_valid (valid_wbI hu l) (valid_wI hu k))

lemma valid_GI {u : (Fin 6 → ℝ) → Fin 3 → ℝ} {uI : Fin 3 → IBB}
    (hu : ∀ k, IBB.Valid (fun z => (u z k : ℂ)) (uI k)) (k : Fin 3) :
    IBB.Valid (fun z => GC k (u z)) (GI uI k) :=
  ibb_mul_valid (ibb_mul_valid (valid_sI hu k) (valid_fI hu k))
    (ibb_mul_valid (valid_QI hu k (other1 k)) (valid_QI hu k (other2 k)))

lemma valid_dsI (k j : Fin 3) : IBB.Valid (fun _ => dsC k j) (dsI k j) := by
  unfold dsC dsI
  split_ifs
  · exact valid_I
  · exact valid_zero

lemma valid_dsbI (k j : Fin 3) : IBB.Valid (fun _ => dsbC k j) (dsbI k j) := by
  unfold dsbC dsbI
  split_ifs
  · exact valid_negI
  · exact valid_zero

lemma valid_dfI (k j : Fin 3) : IBB.Valid (fun _ => dfC k j) (dfI k j) := by
  unfold dfC dfI
  split_ifs
  · exact ibb_mul_valid valid_I (valid_m4aS k)
  · exact valid_zero

lemma valid_dwI {u : (Fin 6 → ℝ) → Fin 3 → ℝ} {uI : Fin 3 → IBB}
    (hu : ∀ k, IBB.Valid (fun z => (u z k : ℂ)) (uI k)) (k j : Fin 3) :
    IBB.Valid (fun z => dwC k j (u z)) (dwI uI k j) :=
  ibb_mul_valid (ibb_mul_valid valid_two (valid_sI hu k)) (valid_dsI k j)

lemma valid_dwbI {u : (Fin 6 → ℝ) → Fin 3 → ℝ} {uI : Fin 3 → IBB}
    (hu : ∀ k, IBB.Valid (fun z => (u z k : ℂ)) (uI k)) (k j : Fin 3) :
    IBB.Valid (fun z => dwbC k j (u z)) (dwbI uI k j) :=
  ibb_mul_valid (ibb_mul_valid valid_two (valid_sbI hu k)) (valid_dsbI k j)

lemma valid_dQI {u : (Fin 6 → ℝ) → Fin 3 → ℝ} {uI : Fin 3 → IBB}
    (hu : ∀ k, IBB.Valid (fun z => (u z k : ℂ)) (uI k)) (k l j : Fin 3) :
    IBB.Valid (fun z => dQC k l j (u z)) (dQI uI k l j) :=
  ibb_add_valid
    (ibb_mul_valid (ibb_sub_valid (valid_dwI hu l j) (valid_dwI hu k j))
      (ibb_sub_valid (valid_wbI hu l) (valid_wI hu k)))
    (ibb_mul_valid (ibb_sub_valid (valid_wI hu l) (valid_wI hu k))
      (ibb_sub_valid (valid_dwbI hu l j) (valid_dwI hu k j)))

lemma valid_dGI {u : (Fin 6 → ℝ) → Fin 3 → ℝ} {uI : Fin 3 → IBB}
    (hu : ∀ k, IBB.Valid (fun z => (u z k : ℂ)) (uI k)) (k j : Fin 3) :
    IBB.Valid (fun z => dGC k j (u z)) (dGI uI k j) :=
  ibb_add_valid
    (ibb_mul_valid
      (ibb_add_valid (ibb_mul_valid (valid_dsI k j) (valid_fI hu k))
        (ibb_mul_valid (valid_sI hu k) (valid_dfI k j)))
      (ibb_mul_valid (valid_QI hu k (other1 k)) (valid_QI hu k (other2 k))))
    (ibb_mul_valid (ibb_mul_valid (valid_sI hu k) (valid_fI hu k))
      (ibb_add_valid (ibb_mul_valid (valid_dQI hu k (other1 k) j) (valid_QI hu k (other2 k)))
        (ibb_mul_valid (valid_QI hu k (other1 k)) (valid_dQI hu k (other2 k) j))))

lemma valid_FpairI (k : Fin 3) : IBB.Valid (Fpair k) (FpairI k) :=
  ibb_sub_valid (valid_GI valid_bVecI k) (ibb_mul_valid (ibb_coord_valid 5) (valid_GI valid_cVecI k))

lemma valid_dFpairI (k : Fin 3) (j : Fin 6) : IBB.Valid (dFpair k j) (dFpairI k j) := by
  fin_cases j
  · exact valid_dGI valid_bVecI k 1
  · exact valid_dGI valid_bVecI k 2
  · exact ibb_mul_valid (ibb_neg_valid (ibb_coord_valid 5)) (valid_dGI valid_cVecI k 0)
  · exact ibb_mul_valid (ibb_neg_valid (ibb_coord_valid 5)) (valid_dGI valid_cVecI k 1)
  · exact ibb_mul_valid (ibb_neg_valid (ibb_coord_valid 5)) (valid_dGI valid_cVecI k 2)
  · exact ibb_neg_valid (valid_GI valid_cVecI k)

-- Extract real/imag centers, center errors, and Lipschitz bounds
def F0I : Fin 6 → ℤ
  | 0 => (FpairI 0).re
  | 1 => (FpairI 0).im
  | 2 => (FpairI 1).re
  | 3 => (FpairI 1).im
  | 4 => (FpairI 2).re
  | 5 => (FpairI 2).im

def FerrI : Fin 6 → ℤ
  | 0 => (FpairI 0).err
  | 1 => (FpairI 0).err
  | 2 => (FpairI 1).err
  | 3 => (FpairI 1).err
  | 4 => (FpairI 2).err
  | 5 => (FpairI 2).err

def J0I (i j : Fin 6) : ℤ :=
  match i with
  | 0 => (dFpairI 0 j).re
  | 1 => (dFpairI 0 j).im
  | 2 => (dFpairI 1 j).re
  | 3 => (dFpairI 1 j).im
  | 4 => (dFpairI 2 j).re
  | 5 => (dFpairI 2 j).im

def JerrI (i j : Fin 6) : ℤ :=
  match i with
  | 0 => (dFpairI 0 j).err
  | 1 => (dFpairI 0 j).err
  | 2 => (dFpairI 1 j).err
  | 3 => (dFpairI 1 j).err
  | 4 => (dFpairI 2 j).err
  | 5 => (dFpairI 2 j).err

def JLI (i j : Fin 6) : ℤ :=
  match i with
  | 0 => (dFpairI 0 j).L
  | 1 => (dFpairI 0 j).L
  | 2 => (dFpairI 1 j).L
  | 3 => (dFpairI 1 j).L
  | 4 => (dFpairI 2 j).L
  | 5 => (dFpairI 2 j).L

lemma F_x0_approx (i : Fin 6) : |F x0R i - (F0I i : ℝ) / SR| ≤ (FerrI i : ℝ) / SR := by
  rcases i with ⟨i, hi⟩
  interval_cases i
  · exact le_trans (Complex.abs_re_le_norm (Fpair 0 x0R - (FpairI 0).center)) (valid_FpairI 0).1
  · exact le_trans (Complex.abs_im_le_norm (Fpair 0 x0R - (FpairI 0).center)) (valid_FpairI 0).1
  · exact le_trans (Complex.abs_re_le_norm (Fpair 1 x0R - (FpairI 1).center)) (valid_FpairI 1).1
  · exact le_trans (Complex.abs_im_le_norm (Fpair 1 x0R - (FpairI 1).center)) (valid_FpairI 1).1
  · exact le_trans (Complex.abs_re_le_norm (Fpair 2 x0R - (FpairI 2).center)) (valid_FpairI 2).1
  · exact le_trans (Complex.abs_im_le_norm (Fpair 2 x0R - (FpairI 2).center)) (valid_FpairI 2).1

lemma JF_x0_approx (i j : Fin 6) : |JF x0R i j - (J0I i j : ℝ) / SR| ≤ (JerrI i j : ℝ) / SR := by
  rcases i with ⟨i, hi⟩
  interval_cases i
  · exact le_trans (Complex.abs_re_le_norm (dFpair 0 j x0R - (dFpairI 0 j).center)) (valid_dFpairI 0 j).1
  · exact le_trans (Complex.abs_im_le_norm (dFpair 0 j x0R - (dFpairI 0 j).center)) (valid_dFpairI 0 j).1
  · exact le_trans (Complex.abs_re_le_norm (dFpair 1 j x0R - (dFpairI 1 j).center)) (valid_dFpairI 1 j).1
  · exact le_trans (Complex.abs_im_le_norm (dFpair 1 j x0R - (dFpairI 1 j).center)) (valid_dFpairI 1 j).1
  · exact le_trans (Complex.abs_re_le_norm (dFpair 2 j x0R - (dFpairI 2 j).center)) (valid_dFpairI 2 j).1
  · exact le_trans (Complex.abs_im_le_norm (dFpair 2 j x0R - (dFpairI 2 j).center)) (valid_dFpairI 2 j).1

lemma JF_sub_le (z : Fin 6 → ℝ) (hz : z ∈ Bbox) (i j : Fin 6) :
    |JF z i j - JF x0R i j| ≤ ((JLI i j : ℝ) / 10) * rR := by
  rcases i with ⟨i, hi⟩
  interval_cases i
  · exact le_trans (Complex.abs_re_le_norm (dFpair 0 j z - dFpair 0 j x0R)) ((valid_dFpairI 0 j).2.1 z hz)
  · exact le_trans (Complex.abs_im_le_norm (dFpair 0 j z - dFpair 0 j x0R)) ((valid_dFpairI 0 j).2.1 z hz)
  · exact le_trans (Complex.abs_re_le_norm (dFpair 1 j z - dFpair 1 j x0R)) ((valid_dFpairI 1 j).2.1 z hz)
  · exact le_trans (Complex.abs_im_le_norm (dFpair 1 j z - dFpair 1 j x0R)) ((valid_dFpairI 1 j).2.1 z hz)
  · exact le_trans (Complex.abs_re_le_norm (dFpair 2 j z - dFpair 2 j x0R)) ((valid_dFpairI 2 j).2.1 z hz)
  · exact le_trans (Complex.abs_im_le_norm (dFpair 2 j z - dFpair 2 j x0R)) ((valid_dFpairI 2 j).2.1 z hz)

-- Pure-Int verification checks (verified directly by kernel rfl!)
def sum6I (f : Fin 6 → ℤ) : ℤ := f 0 + f 1 + f 2 + f 3 + f 4 + f 5

lemma sum6I_eq_sum (f : Fin 6 → ℤ) : sum6I f = ∑ l : Fin 6, f l :=
  (Fin.sum_univ_six f).symm

def check_AF0 : Bool :=
  (List.finRange 6).all fun i =>
    decide (iabs (sum6I fun l => AQ_int i l * F0I l) +
            sum6I (fun l => iabs (AQ_int i l) * FerrI l) ≤ 1250000000)

def check_IJA : Bool :=
  (List.finRange 6).all fun i =>
    decide (sum6I (fun j =>
      iabs ((if i = j then 50000 * S else 0) - sum6I fun l => J0I i l * AQ_int l j) +
      sum6I fun l => JerrI i l * iabs (AQ_int l j)) ≤ 25000 * S)

def check_lip : Bool :=
  (List.finRange 6).all fun i =>
    decide (sum6I (fun j =>
      iabs ((if i = j then 50000 * S else 0) - sum6I fun l => AQ_int i l * J0I l j) +
      sum6I (fun l => iabs (AQ_int i l) * JerrI l j) +
      sum6I (fun l => iabs (AQ_int i l) * JLI l j * 10000)) ≤ 25000 * S)

lemma hcheck_AF0 : check_AF0 = true := rfl
lemma hcheck_IJA : check_IJA = true := rfl
lemma hcheck_lip : check_lip = true := rfl

lemma AR_eq_div (i j : Fin 6) : AR i j = (AQ_int i j : ℝ) / 50000 := by
  simp [AR, AQ]

lemma AF0_bound (i : Fin 6) : |∑ l : Fin 6, AR i l * F x0R l| ≤ rR / 4 := by
  have h1 := List.all_eq_true.mp hcheck_AF0 i (List.mem_finRange i)
  have hint : iabs (sum6I fun l => AQ_int i l * F0I l) +
      sum6I (fun l => iabs (AQ_int i l) * FerrI l) ≤ 1250000000 := of_decide_eq_true h1
  rw [sum6I_eq_sum, sum6I_eq_sum] at hint
  have hr : |(∑ l : Fin 6, (AQ_int i l : ℝ) * (F0I l : ℝ))| +
      ∑ l : Fin 6, |(AQ_int i l : ℝ)| * (FerrI l : ℝ) ≤ (1250000000 : ℝ) := by
    have hcast : ((iabs (∑ l : Fin 6, AQ_int i l * F0I l) +
        ∑ l : Fin 6, iabs (AQ_int i l) * FerrI l : ℤ) : ℝ) ≤ (1250000000 : ℝ) := by
      exact_mod_cast hint
    simpa [iabs_cast] using hcast
  have hsplit : ∑ l : Fin 6, AR i l * F x0R l =
      (∑ l : Fin 6, (AQ_int i l : ℝ) * (F0I l : ℝ)) / (50000 * SR) +
      ∑ l : Fin 6, AR i l * (F x0R l - (F0I l : ℝ) / SR) := by
    simp only [AR_eq_div, mul_sub, Finset.sum_sub_distrib, Finset.sum_div]
    have : ∀ l : Fin 6, (AQ_int i l : ℝ) * (F0I l : ℝ) / (50000 * SR) =
        (AQ_int i l : ℝ) / 50000 * ((F0I l : ℝ) / SR) := fun l => by ring
    simp_rw [this]
    ring
  rw [hsplit]
  have hSpos : (0 : ℝ) < 50000 * SR := by unfold SR S; norm_num
  have htail : |∑ l : Fin 6, AR i l * (F x0R l - (F0I l : ℝ) / SR)| ≤
      (∑ l : Fin 6, |(AQ_int i l : ℝ)| * (FerrI l : ℝ)) / (50000 * SR) := by
    calc |∑ l : Fin 6, AR i l * (F x0R l - (F0I l : ℝ) / SR)|
        ≤ ∑ l : Fin 6, |AR i l * (F x0R l - (F0I l : ℝ) / SR)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ l : Fin 6, (|(AQ_int i l : ℝ)| / 50000) * |F x0R l - (F0I l : ℝ) / SR| := by
          refine Finset.sum_congr rfl fun l _ => by rw [abs_mul, AR_eq_div, abs_div]; norm_num
      _ ≤ ∑ l : Fin 6, (|(AQ_int i l : ℝ)| / 50000) * ((FerrI l : ℝ) / SR) :=
          Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (F_x0_approx l) (by positivity)
      _ = (∑ l : Fin 6, |(AQ_int i l : ℝ)| * (FerrI l : ℝ)) / (50000 * SR) := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun l _ => by ring
  calc |(∑ l : Fin 6, (AQ_int i l : ℝ) * (F0I l : ℝ)) / (50000 * SR) +
        ∑ l : Fin 6, AR i l * (F x0R l - (F0I l : ℝ) / SR)|
      ≤ |(∑ l : Fin 6, (AQ_int i l : ℝ) * (F0I l : ℝ)) / (50000 * SR)| +
        |∑ l : Fin 6, AR i l * (F x0R l - (F0I l : ℝ) / SR)| := abs_add_le _ _
    _ ≤ |(∑ l : Fin 6, (AQ_int i l : ℝ) * (F0I l : ℝ))| / (50000 * SR) +
        (∑ l : Fin 6, |(AQ_int i l : ℝ)| * (FerrI l : ℝ)) / (50000 * SR) := by
        rw [abs_div, abs_of_pos hSpos]
        exact add_le_add (le_refl _) htail
    _ = (|(∑ l : Fin 6, (AQ_int i l : ℝ) * (F0I l : ℝ))| +
         ∑ l : Fin 6, |(AQ_int i l : ℝ)| * (FerrI l : ℝ)) / (50000 * SR) := by ring
    _ ≤ (1250000000 : ℝ) / (50000 * SR) := div_le_div_of_nonneg_right hr (le_of_lt hSpos)
    _ = rR / 4 := by unfold rR rQ SR S; norm_num

lemma IJA_bound (i : Fin 6) :
    ∑ j : Fin 6, |(if i = j then (1 : ℝ) else 0) - ∑ l : Fin 6, JF x0R i l * AR l j| ≤ 1 / 2 := by
  have h1 := List.all_eq_true.mp hcheck_IJA i (List.mem_finRange i)
  have hint : sum6I (fun j =>
      iabs ((if i = j then 50000 * S else 0) - sum6I fun l => J0I i l * AQ_int l j) +
      sum6I fun l => JerrI i l * iabs (AQ_int l j)) ≤ 25000 * S := of_decide_eq_true h1
  simp only [sum6I_eq_sum] at hint
  have hSpos : (0 : ℝ) < 50000 * SR := by unfold SR S; norm_num
  have hr : (∑ j : Fin 6,
      (|(if i = j then 50000 * SR else 0) - ∑ l : Fin 6, (J0I i l : ℝ) * (AQ_int l j : ℝ)| +
       ∑ l : Fin 6, (JerrI i l : ℝ) * |(AQ_int l j : ℝ)|)) ≤ 25000 * SR := by
    have hcast : ((∑ j : Fin 6,
        (iabs ((if i = j then 50000 * S else 0) - ∑ l : Fin 6, J0I i l * AQ_int l j) +
         ∑ l : Fin 6, JerrI i l * iabs (AQ_int l j)) : ℤ) : ℝ) ≤ ((25000 * S : ℤ) : ℝ) := by
      exact_mod_cast hint
    have hite : ∀ j : Fin 6, (((if i = j then 50000 * S else 0 : ℤ) : ℝ)) =
        if i = j then 50000 * SR else 0 := fun j => by split_ifs <;> simp [SR]
    simpa [iabs_cast, hite, SR] using hcast
  have hterm : ∀ j : Fin 6,
      |(if i = j then (1 : ℝ) else 0) - ∑ l : Fin 6, JF x0R i l * AR l j| ≤
      (|(if i = j then 50000 * SR else 0) - ∑ l : Fin 6, (J0I i l : ℝ) * (AQ_int l j : ℝ)| +
       ∑ l : Fin 6, (JerrI i l : ℝ) * |(AQ_int l j : ℝ)|) / (50000 * SR) := by
    intro j
    have hsplit : (if i = j then (1 : ℝ) else 0) - ∑ l : Fin 6, JF x0R i l * AR l j =
        ((if i = j then 50000 * SR else 0) - ∑ l : Fin 6, (J0I i l : ℝ) * (AQ_int l j : ℝ)) / (50000 * SR) -
        ∑ l : Fin 6, (JF x0R i l - (J0I i l : ℝ) / SR) * AR l j := by
      have hite : (if i = j then 50000 * SR else 0) / (50000 * SR) = if i = j then (1 : ℝ) else 0 := by
        split_ifs
        · exact div_self (ne_of_gt hSpos)
        · exact zero_div _
      rw [sub_div, hite, Finset.sum_div]
      simp only [AR_eq_div, sub_mul, Finset.sum_sub_distrib]
      have hterm' : ∀ l : Fin 6, (J0I i l : ℝ) * (AQ_int l j : ℝ) / (50000 * SR) =
          ((J0I i l : ℝ) / SR) * ((AQ_int l j : ℝ) / 50000) := fun l => by ring
      simp_rw [hterm']
      ring
    rw [hsplit]
    have htail : |∑ l : Fin 6, (JF x0R i l - (J0I i l : ℝ) / SR) * AR l j| ≤
        (∑ l : Fin 6, (JerrI i l : ℝ) * |(AQ_int l j : ℝ)|) / (50000 * SR) := by
      calc |∑ l : Fin 6, (JF x0R i l - (J0I i l : ℝ) / SR) * AR l j|
          ≤ ∑ l : Fin 6, |(JF x0R i l - (J0I i l : ℝ) / SR) * AR l j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ l : Fin 6, |JF x0R i l - (J0I i l : ℝ) / SR| * (|(AQ_int l j : ℝ)| / 50000) := by
            refine Finset.sum_congr rfl fun l _ => by rw [abs_mul, AR_eq_div, abs_div]; norm_num
        _ ≤ ∑ l : Fin 6, ((JerrI i l : ℝ) / SR) * (|(AQ_int l j : ℝ)| / 50000) :=
            Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (JF_x0_approx i l) (by positivity)
        _ = (∑ l : Fin 6, (JerrI i l : ℝ) * |(AQ_int l j : ℝ)|) / (50000 * SR) := by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun l _ => by ring
    refine le_trans (abs_sub _ _) ?_
    rw [abs_div, abs_of_pos hSpos, add_div]
    exact add_le_add (le_refl _) htail
  calc ∑ j : Fin 6, |(if i = j then (1 : ℝ) else 0) - ∑ l : Fin 6, JF x0R i l * AR l j|
      ≤ ∑ j : Fin 6, (|(if i = j then 50000 * SR else 0) - ∑ l : Fin 6, (J0I i l : ℝ) * (AQ_int l j : ℝ)| +
         ∑ l : Fin 6, (JerrI i l : ℝ) * |(AQ_int l j : ℝ)|) / (50000 * SR) :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = (∑ j : Fin 6, (|(if i = j then 50000 * SR else 0) - ∑ l : Fin 6, (J0I i l : ℝ) * (AQ_int l j : ℝ)| +
         ∑ l : Fin 6, (JerrI i l : ℝ) * |(AQ_int l j : ℝ)|)) / (50000 * SR) := (Finset.sum_div _ _ _).symm
    _ ≤ (25000 * SR) / (50000 * SR) := div_le_div_of_nonneg_right hr (le_of_lt hSpos)
    _ = 1 / 2 := by unfold SR S; norm_num

lemma dTmap_row_bound (z : Fin 6 → ℝ) (hz : z ∈ Bbox) (i : Fin 6) :
    ∑ j : Fin 6, |dTmap z i j| ≤ 1 / 2 := by
  have h1 := List.all_eq_true.mp hcheck_lip i (List.mem_finRange i)
  have hint : sum6I (fun j =>
      iabs ((if i = j then 50000 * S else 0) - sum6I fun l => AQ_int i l * J0I l j) +
      sum6I (fun l => iabs (AQ_int i l) * JerrI l j) +
      sum6I (fun l => iabs (AQ_int i l) * JLI l j * 10000)) ≤ 25000 * S := of_decide_eq_true h1
  simp only [sum6I_eq_sum] at hint
  have hSpos : (0 : ℝ) < 50000 * SR := by unfold SR S; norm_num
  have hr : (∑ j : Fin 6,
      (|(if i = j then 50000 * SR else 0) - ∑ l : Fin 6, (AQ_int i l : ℝ) * (J0I l j : ℝ)| +
       ∑ l : Fin 6, |(AQ_int i l : ℝ)| * (JerrI l j : ℝ) +
       ∑ l : Fin 6, |(AQ_int i l : ℝ)| * (JLI l j : ℝ) * 10000)) ≤ 25000 * SR := by
    have hcast : ((∑ j : Fin 6,
        (iabs ((if i = j then 50000 * S else 0) - ∑ l : Fin 6, AQ_int i l * J0I l j) +
         ∑ l : Fin 6, iabs (AQ_int i l) * JerrI l j +
         ∑ l : Fin 6, iabs (AQ_int i l) * JLI l j * 10000) : ℤ) : ℝ) ≤ ((25000 * S : ℤ) : ℝ) := by
      exact_mod_cast hint
    have hite : ∀ j : Fin 6, (((if i = j then 50000 * S else 0 : ℤ) : ℝ)) =
        if i = j then 50000 * SR else 0 := fun j => by split_ifs <;> simp [SR]
    simpa [iabs_cast, hite, SR] using hcast
  have hterm : ∀ j : Fin 6,
      |dTmap z i j| ≤
      (|(if i = j then 50000 * SR else 0) - ∑ l : Fin 6, (AQ_int i l : ℝ) * (J0I l j : ℝ)| +
       ∑ l : Fin 6, |(AQ_int i l : ℝ)| * (JerrI l j : ℝ) +
       ∑ l : Fin 6, |(AQ_int i l : ℝ)| * (JLI l j : ℝ) * 10000) / (50000 * SR) := by
    intro j
    have hsplit : dTmap z i j =
        ((if i = j then 50000 * SR else 0) - ∑ l : Fin 6, (AQ_int i l : ℝ) * (J0I l j : ℝ)) / (50000 * SR) -
        ∑ l : Fin 6, AR i l * (JF x0R l j - (J0I l j : ℝ) / SR) -
        ∑ l : Fin 6, AR i l * (JF z l j - JF x0R l j) := by
      unfold dTmap
      have hite : (if i = j then 50000 * SR else 0) / (50000 * SR) = if i = j then (1 : ℝ) else 0 := by
        split_ifs
        · exact div_self (ne_of_gt hSpos)
        · exact zero_div _
      rw [sub_div, hite, Finset.sum_div]
      simp only [AR_eq_div, mul_sub, Finset.sum_sub_distrib]
      have hterm' : ∀ l : Fin 6, (AQ_int i l : ℝ) * (J0I l j : ℝ) / (50000 * SR) =
          ((AQ_int i l : ℝ) / 50000) * ((J0I l j : ℝ) / SR) := fun l => by ring
      simp_rw [hterm']
      ring
    rw [hsplit]
    have htail1 : |∑ l : Fin 6, AR i l * (JF x0R l j - (J0I l j : ℝ) / SR)| ≤
        (∑ l : Fin 6, |(AQ_int i l : ℝ)| * (JerrI l j : ℝ)) / (50000 * SR) := by
      calc |∑ l : Fin 6, AR i l * (JF x0R l j - (J0I l j : ℝ) / SR)|
          ≤ ∑ l : Fin 6, |AR i l * (JF x0R l j - (J0I l j : ℝ) / SR)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ l : Fin 6, (|(AQ_int i l : ℝ)| / 50000) * |JF x0R l j - (J0I l j : ℝ) / SR| := by
            refine Finset.sum_congr rfl fun l _ => by rw [abs_mul, AR_eq_div, abs_div]; norm_num
        _ ≤ ∑ l : Fin 6, (|(AQ_int i l : ℝ)| / 50000) * ((JerrI l j : ℝ) / SR) :=
            Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (JF_x0_approx l j) (by positivity)
        _ = (∑ l : Fin 6, |(AQ_int i l : ℝ)| * (JerrI l j : ℝ)) / (50000 * SR) := by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun l _ => by ring
    have htail2 : |∑ l : Fin 6, AR i l * (JF z l j - JF x0R l j)| ≤
        (∑ l : Fin 6, |(AQ_int i l : ℝ)| * (JLI l j : ℝ) * 10000) / (50000 * SR) := by
      calc |∑ l : Fin 6, AR i l * (JF z l j - JF x0R l j)|
          ≤ ∑ l : Fin 6, |AR i l * (JF z l j - JF x0R l j)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ l : Fin 6, (|(AQ_int i l : ℝ)| / 50000) * |JF z l j - JF x0R l j| := by
            refine Finset.sum_congr rfl fun l _ => by rw [abs_mul, AR_eq_div, abs_div]; norm_num
        _ ≤ ∑ l : Fin 6, (|(AQ_int i l : ℝ)| / 50000) * (((JLI l j : ℝ) / 10) * rR) :=
            Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (JF_sub_le z hz l j) (by positivity)
        _ = (∑ l : Fin 6, |(AQ_int i l : ℝ)| * (JLI l j : ℝ) * 10000) / (50000 * SR) := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun l _ => ?_
            unfold rR rQ SR S; ring
    have htri : |((if i = j then 50000 * SR else 0) - ∑ l : Fin 6, (AQ_int i l : ℝ) * (J0I l j : ℝ)) / (50000 * SR) -
        ∑ l : Fin 6, AR i l * (JF x0R l j - (J0I l j : ℝ) / SR) -
        ∑ l : Fin 6, AR i l * (JF z l j - JF x0R l j)| ≤
        |((if i = j then 50000 * SR else 0) - ∑ l : Fin 6, (AQ_int i l : ℝ) * (J0I l j : ℝ)) / (50000 * SR)| +
        |∑ l : Fin 6, AR i l * (JF x0R l j - (J0I l j : ℝ) / SR)| +
        |∑ l : Fin 6, AR i l * (JF z l j - JF x0R l j)| :=
      le_trans (abs_sub _ _) (add_le_add (abs_sub _ _) (le_refl _))
    rw [abs_div, abs_of_pos hSpos] at htri
    refine le_trans htri ?_
    rw [add_div, add_div]
    exact add_le_add (add_le_add (le_refl _) htail1) htail2
  calc ∑ j : Fin 6, |dTmap z i j|
      ≤ ∑ j : Fin 6, (|(if i = j then 50000 * SR else 0) - ∑ l : Fin 6, (AQ_int i l : ℝ) * (J0I l j : ℝ)| +
         ∑ l : Fin 6, |(AQ_int i l : ℝ)| * (JerrI l j : ℝ) +
         ∑ l : Fin 6, |(AQ_int i l : ℝ)| * (JLI l j : ℝ) * 10000) / (50000 * SR) :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = (∑ j : Fin 6, (|(if i = j then 50000 * SR else 0) - ∑ l : Fin 6, (AQ_int i l : ℝ) * (J0I l j : ℝ)| +
         ∑ l : Fin 6, |(AQ_int i l : ℝ)| * (JerrI l j : ℝ) +
         ∑ l : Fin 6, |(AQ_int i l : ℝ)| * (JLI l j : ℝ) * 10000)) / (50000 * SR) :=
        (Finset.sum_div _ _ _).symm
    _ ≤ (25000 * SR) / (50000 * SR) := div_le_div_of_nonneg_right hr (le_of_lt hSpos)
    _ = 1 / 2 := by unfold SR S; norm_num

-- 1D calculus along segments for Mean Value Theorem
lemma hasDerivAt_ofReal {f : ℝ → ℝ} {f' t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s : ℂ)) (f' : ℂ) t :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h

lemma hasDerivAt_re {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s).re) f'.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h

lemma hasDerivAt_im {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s).im) f'.im t :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h

lemma hasDerivAt_GC {u : ℝ → Fin 3 → ℝ} {u' : Fin 3 → ℝ} {t : ℝ}
    (hu : ∀ j : Fin 3, HasDerivAt (fun s => u s j) (u' j) t) (k : Fin 3) :
    HasDerivAt (fun s => GC k (u s)) (∑ j : Fin 3, dGC k j (u t) * (u' j : ℂ)) t := by
  have hs : ∀ m : Fin 3, HasDerivAt (fun s => sC m (u s))
      (∑ j : Fin 3, dsC m j * (u' j : ℂ)) t := fun m => by
    unfold sC
    have h1 : HasDerivAt (fun s => (aR m : ℂ) + Complex.I * (u s m : ℂ))
        (0 + Complex.I * (u' m : ℂ)) t :=
      (hasDerivAt_const t _).add ((hasDerivAt_ofReal (hu m)).const_mul Complex.I)
    refine h1.congr_deriv ?_
    rw [zero_add, Finset.sum_eq_single m]
    · simp [dsC]
    · intro j _ hjm; simp [dsC, hjm]
    · intro hm; exact absurd (Finset.mem_univ m) hm
  have hsb : ∀ m : Fin 3, HasDerivAt (fun s => sbC m (u s))
      (∑ j : Fin 3, dsbC m j * (u' j : ℂ)) t := fun m => by
    unfold sbC
    have h1 : HasDerivAt (fun s => (aR m : ℂ) - Complex.I * (u s m : ℂ))
        (0 - Complex.I * (u' m : ℂ)) t :=
      (hasDerivAt_const t _).sub ((hasDerivAt_ofReal (hu m)).const_mul Complex.I)
    refine h1.congr_deriv ?_
    rw [zero_sub, Finset.sum_eq_single m]
    · simp [dsbC]
    · intro j _ hjm; simp [dsbC, hjm]
    · intro hm; exact absurd (Finset.mem_univ m) hm
  have hf : ∀ m : Fin 3, HasDerivAt (fun s => fC m (u s))
      (∑ j : Fin 3, dfC m j * (u' j : ℂ)) t := fun m => by
    unfold fC
    have h1 := (hasDerivAt_ofReal (hu m)).const_mul (Complex.I * ((-4 * aR m : ℝ) : ℂ))
    refine h1.congr_deriv ?_
    rw [Finset.sum_eq_single m]
    · simp [dfC]
    · intro j _ hjm; simp [dfC, hjm]
    · intro hm; exact absurd (Finset.mem_univ m) hm
  have hw : ∀ m : Fin 3, HasDerivAt (fun s => wC m (u s))
      (∑ j : Fin 3, dwC m j (u t) * (u' j : ℂ)) t := fun m => by
    unfold wC
    refine ((hs m).mul (hs m)).congr_deriv ?_
    simp only [dwC, Finset.sum_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hwb : ∀ m : Fin 3, HasDerivAt (fun s => wbC m (u s))
      (∑ j : Fin 3, dwbC m j (u t) * (u' j : ℂ)) t := fun m => by
    unfold wbC
    refine ((hsb m).mul (hsb m)).congr_deriv ?_
    simp only [dwbC, Finset.sum_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hQ : ∀ l : Fin 3, HasDerivAt (fun s => QC k l (u s))
      (∑ j : Fin 3, dQC k l j (u t) * (u' j : ℂ)) t := fun l => by
    unfold QC
    refine (((hw l).sub (hw k)).mul ((hwb l).sub (hw k))).congr_deriv ?_
    simp only [dQC, Pi.sub_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have h01 : HasDerivAt (fun s => sC k (u s) * fC k (u s))
      (∑ j : Fin 3, (dsC k j * fC k (u t) + sC k (u t) * dfC k j) * (u' j : ℂ)) t := by
    refine ((hs k).mul (hf k)).congr_deriv ?_
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have h23 : HasDerivAt (fun s => QC k (other1 k) (u s) * QC k (other2 k) (u s))
      (∑ j : Fin 3, (dQC k (other1 k) j (u t) * QC k (other2 k) (u t) +
        QC k (other1 k) (u t) * dQC k (other2 k) j (u t)) * (u' j : ℂ)) t := by
    refine ((hQ (other1 k)).mul (hQ (other2 k))).congr_deriv ?_
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  unfold GC
  refine (h01.mul h23).congr_deriv ?_
  simp only [dGC, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma hasDerivAt_Tmap_seg (x y : Fin 6 → ℝ) (i : Fin 6) (t : ℝ) :
    HasDerivAt (fun s => Tmap (fun j => y j + s * (x j - y j)) i)
      (∑ j : Fin 6, dTmap (fun k => y k + t * (x k - y k)) i j * (x j - y j)) t := by
  let γ : ℝ → Fin 6 → ℝ := fun s j => y j + s * (x j - y j)
  have hγ : ∀ j : Fin 6, HasDerivAt (fun s => γ s j) (x j - y j) t := fun j => by
    have h1 : HasDerivAt (fun s => s * (x j - y j)) (1 * (x j - y j)) t :=
      (hasDerivAt_id t).mul_const (x j - y j)
    have h2 : HasDerivAt (fun s => y j + s * (x j - y j)) (0 + 1 * (x j - y j)) t :=
      (hasDerivAt_const t (y j)).add h1
    exact h2.congr_deriv (by ring)
  have hb : ∀ m : Fin 3, HasDerivAt (fun s => bVec (γ s) m)
      (match m with | 0 => 0 | 1 => x 0 - y 0 | 2 => x 1 - y 1) t := fun m => by
    fin_cases m
    · exact hasDerivAt_const t 1
    · exact hγ 0
    · exact hγ 1
  have hc : ∀ m : Fin 3, HasDerivAt (fun s => cVec (γ s) m)
      (match m with | 0 => x 2 - y 2 | 1 => x 3 - y 3 | 2 => x 4 - y 4) t := fun m => by
    fin_cases m
    · exact hγ 2
    · exact hγ 3
    · exact hγ 4
  have hFp : ∀ k : Fin 3, HasDerivAt (fun s => Fpair k (γ s))
      (∑ j : Fin 6, dFpair k j (γ t) * ((x j - y j : ℝ) : ℂ)) t := fun k => by
    unfold Fpair
    have h1 := hasDerivAt_GC hb k
    have h2 := (hasDerivAt_ofReal (hγ 5)).mul (hasDerivAt_GC hc k)
    refine (h1.sub h2).congr_deriv ?_
    simp only [Fin.sum_univ_three, Fin.sum_univ_six, dFpair]
    push_cast
    ring
  have hF : ∀ l : Fin 6, HasDerivAt (fun s => F (γ s) l)
      (∑ j : Fin 6, JF (γ t) l j * (x j - y j)) t := fun l => by
    rcases l with ⟨l, hl⟩
    interval_cases l
    · exact (hasDerivAt_re (hFp 0)).congr_deriv (by simp [JF, Complex.re_sum])
    · exact (hasDerivAt_im (hFp 0)).congr_deriv (by simp [JF, Complex.im_sum])
    · exact (hasDerivAt_re (hFp 1)).congr_deriv (by simp [JF, Complex.re_sum])
    · exact (hasDerivAt_im (hFp 1)).congr_deriv (by simp [JF, Complex.im_sum])
    · exact (hasDerivAt_re (hFp 2)).congr_deriv (by simp [JF, Complex.re_sum])
    · exact (hasDerivAt_im (hFp 2)).congr_deriv (by simp [JF, Complex.im_sum])
  have hsum : HasDerivAt (fun s => ∑ l : Fin 6, AR i l * F (γ s) l)
      (∑ l : Fin 6, AR i l * ∑ j : Fin 6, JF (γ t) l j * (x j - y j)) t :=
    HasDerivAt.fun_sum fun l _ => (hF l).const_mul (AR i l)
  have hderiv : (x i - y i) - ∑ l : Fin 6, AR i l * ∑ j : Fin 6, JF (γ t) l j * (x j - y j) =
      ∑ j : Fin 6, dTmap (γ t) i j * (x j - y j) := by
    simp only [dTmap, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_mul, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
  unfold Tmap
  rw [← hderiv]
  exact (hγ i).sub hsum

-- Contraction and Banach fixed point on Bbox
lemma seg_mem_Bbox {x y : Fin 6 → ℝ} (hx : x ∈ Bbox) (hy : y ∈ Bbox)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (fun j => y j + t * (x j - y j)) ∈ Bbox := by
  rw [Bbox, Metric.mem_closedBall, dist_pi_le_iff (by unfold rR rQ; norm_num)]
  intro j
  have hxj : |x j - x0R j| ≤ rR := by
    simpa [Real.dist_eq] using le_trans (dist_le_pi_dist x x0R j) (Metric.mem_closedBall.mp hx)
  have hyj : |y j - x0R j| ≤ rR := by
    simpa [Real.dist_eq] using le_trans (dist_le_pi_dist y x0R j) (Metric.mem_closedBall.mp hy)
  rw [Real.dist_eq]
  have hcomb : y j + t * (x j - y j) - x0R j = (1 - t) * (y j - x0R j) + t * (x j - x0R j) := by ring
  rw [hcomb]
  calc |(1 - t) * (y j - x0R j) + t * (x j - x0R j)|
      ≤ |(1 - t) * (y j - x0R j)| + |t * (x j - x0R j)| := abs_add_le _ _
    _ = (1 - t) * |y j - x0R j| + t * |x j - x0R j| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
    _ ≤ (1 - t) * rR + t * rR :=
        add_le_add (mul_le_mul_of_nonneg_left hyj (by linarith)) (mul_le_mul_of_nonneg_left hxj ht0)
    _ = rR := by ring

lemma Tmap_lip {x y : Fin 6 → ℝ} (hx : x ∈ Bbox) (hy : y ∈ Bbox) :
    dist (Tmap x) (Tmap y) ≤ (1 / 2) * dist x y := by
  rw [dist_pi_le_iff (mul_nonneg (by norm_num) dist_nonneg)]
  intro i
  rw [Real.dist_eq]
  let g : ℝ → ℝ := fun s => Tmap (fun j => y j + s * (x j - y j)) i
  have hdiff : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt g (∑ j : Fin 6, dTmap (fun k => y k + s * (x k - y k)) i j * (x j - y j)) s :=
    fun s _ => hasDerivAt_Tmap_seg x y i s
  obtain ⟨c, ⟨hc0, hc1⟩, hslope⟩ := exists_hasDerivAt_eq_slope g
    (fun s => ∑ j : Fin 6, dTmap (fun k => y k + s * (x k - y k)) i j * (x j - y j))
    (by norm_num : (0 : ℝ) < 1)
    (fun s hs => (hdiff s hs).continuousAt.continuousWithinAt)
    (fun s hs => hdiff s ⟨le_of_lt hs.1, le_of_lt hs.2⟩)
  have hg1 : g 1 = Tmap x i := by simp [g]
  have hg0 : g 0 = Tmap y i := by simp [g]
  rw [hg1, hg0, sub_zero, div_one] at hslope
  rw [← hslope]
  have hcmem : (fun k => y k + c * (x k - y k)) ∈ Bbox :=
    seg_mem_Bbox hx hy (le_of_lt hc0) (le_of_lt hc1)
  calc |∑ j : Fin 6, dTmap (fun k => y k + c * (x k - y k)) i j * (x j - y j)|
      ≤ ∑ j : Fin 6, |dTmap (fun k => y k + c * (x k - y k)) i j * (x j - y j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin 6, |dTmap (fun k => y k + c * (x k - y k)) i j| * |x j - y j| := by
        simp [abs_mul]
    _ ≤ ∑ j : Fin 6, |dTmap (fun k => y k + c * (x k - y k)) i j| * dist x y := by
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        simpa [Real.dist_eq] using dist_le_pi_dist x y j
    _ = (∑ j : Fin 6, |dTmap (fun k => y k + c * (x k - y k)) i j|) * dist x y := by
        rw [Finset.sum_mul]
    _ ≤ (1 / 2) * dist x y :=
        mul_le_mul_of_nonneg_right (dTmap_row_bound _ hcmem i) dist_nonneg

lemma Tmap_x0_dist : dist (Tmap x0R) x0R ≤ rR / 4 := by
  rw [dist_pi_le_iff (by unfold rR rQ; norm_num)]
  intro i
  rw [Real.dist_eq]
  have hsub : Tmap x0R i - x0R i = -(∑ l : Fin 6, AR i l * F x0R l) := by
    unfold Tmap; ring
  rw [hsub, abs_neg]
  exact AF0_bound i

lemma Tmap_maps_Bbox {x : Fin 6 → ℝ} (hx : x ∈ Bbox) : Tmap x ∈ Bbox := by
  have hx0 : x0R ∈ Bbox := Metric.mem_closedBall_self (by unfold rR rQ; norm_num)
  have h1 := Tmap_lip hx hx0
  have h2 := Tmap_x0_dist
  have hx_dist : dist x x0R ≤ rR := Metric.mem_closedBall.mp hx
  rw [Bbox, Metric.mem_closedBall]
  calc dist (Tmap x) x0R
      ≤ dist (Tmap x) (Tmap x0R) + dist (Tmap x0R) x0R := dist_triangle _ _ _
    _ ≤ (1 / 2) * dist x x0R + rR / 4 := add_le_add h1 h2
    _ ≤ (1 / 2) * rR + rR / 4 := by linarith
    _ ≤ rR := by unfold rR rQ; norm_num

lemma exists_fixedPoint_Bbox : ∃ x ∈ Bbox, Tmap x = x := by
  let seq : ℕ → (Fin 6 → ℝ) := fun n => Nat.rec x0R (fun _ prev => Tmap prev) n
  have hseq_succ : ∀ n, seq (n + 1) = Tmap (seq n) := fun _ => rfl
  have hseq_mem : ∀ n, seq n ∈ Bbox := by
    intro n
    induction n with
    | zero => exact Metric.mem_closedBall_self (by unfold rR rQ; norm_num)
    | succ n ih => exact Tmap_maps_Bbox ih
  have hseq_step : ∀ n, dist (seq n) (seq (n + 1)) ≤ (rR / 4) * (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero =>
      simp only [pow_zero, mul_one, hseq_succ]
      rw [dist_comm]
      exact Tmap_x0_dist
    | succ n ih =>
      rw [hseq_succ (n + 1), hseq_succ n, pow_succ]
      calc dist (Tmap (seq n)) (Tmap (seq (n + 1)))
          ≤ (1 / 2) * dist (seq n) (seq (n + 1)) := Tmap_lip (hseq_mem n) (hseq_mem (n + 1))
        _ ≤ (1 / 2) * ((rR / 4) * (1 / 2) ^ n) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (rR / 4) * ((1 / 2) ^ n * (1 / 2)) := by ring
  have hcauchy : CauchySeq seq :=
    cauchySeq_of_le_geometric (1 / 2) (rR / 4) (by norm_num) hseq_step
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hxB : x ∈ Bbox :=
    Metric.isClosed_closedBall.mem_of_tendsto hx (Filter.Eventually.of_forall hseq_mem)
  have hT_tendsto : Filter.Tendsto (fun n => Tmap (seq n)) Filter.atTop (nhds (Tmap x)) := by
    rw [Metric.tendsto_atTop] at hx ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hx ε hε
    refine ⟨N, fun n hn => ?_⟩
    calc dist (Tmap (seq n)) (Tmap x)
        ≤ (1 / 2) * dist (seq n) x := Tmap_lip (hseq_mem n) hxB
      _ < (1 / 2) * ε := mul_lt_mul_of_pos_left (hN n hn) (by norm_num)
      _ < ε := by linarith
  have hshift : Filter.Tendsto (fun n => Tmap (seq n)) Filter.atTop (nhds x) :=
    hx.comp (Filter.tendsto_add_atTop_nat 1)
  exact ⟨x, hxB, tendsto_nhds_unique hT_tendsto hshift⟩

lemma AR_injective {y : Fin 6 → ℝ} (hy : ∀ i : Fin 6, ∑ l : Fin 6, AR i l * y l = 0) :
    ∀ i : Fin 6, y i = 0 := by
  let M : ℝ := Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (fun j : Fin 6 => |y j|)
  have hleM : ∀ j : Fin 6, |y j| ≤ M := fun j =>
    Finset.le_sup' (f := fun k : Fin 6 => |y k|) (Finset.mem_univ j)
  have hM0 : 0 ≤ M := le_trans (abs_nonneg (y 0)) (hleM 0)
  have hbound : ∀ i : Fin 6, |y i| ≤ (1 / 2) * M := fun i => by
    have hzero : ∑ l : Fin 6, JF x0R i l * ∑ j : Fin 6, AR l j * y j = 0 :=
      Finset.sum_eq_zero fun l _ => by rw [hy l, mul_zero]
    have hEq : y i = ∑ j : Fin 6, ((if i = j then (1 : ℝ) else 0) -
        ∑ l : Fin 6, JF x0R i l * AR l j) * y j := by
      simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hrewrite : ∑ l : Fin 6, ∑ j : Fin 6, JF x0R i l * AR l j * y j = 0 := by
        convert hzero using 1
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hrewrite, sub_zero]
    rw [hEq]
    calc |∑ j : Fin 6, ((if i = j then (1 : ℝ) else 0) - ∑ l : Fin 6, JF x0R i l * AR l j) * y j|
        ≤ ∑ j : Fin 6, |((if i = j then (1 : ℝ) else 0) - ∑ l : Fin 6, JF x0R i l * AR l j) * y j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin 6, |(if i = j then (1 : ℝ) else 0) - ∑ l : Fin 6, JF x0R i l * AR l j| * |y j| := by
          simp [abs_mul]
      _ ≤ ∑ j : Fin 6, |(if i = j then (1 : ℝ) else 0) - ∑ l : Fin 6, JF x0R i l * AR l j| * M :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hleM j) (abs_nonneg _)
      _ = (∑ j : Fin 6, |(if i = j then (1 : ℝ) else 0) - ∑ l : Fin 6, JF x0R i l * AR l j|) * M := by
          rw [Finset.sum_mul]
      _ ≤ (1 / 2) * M := mul_le_mul_of_nonneg_right (IJA_bound i) hM0
  have hM_le : M ≤ (1 / 2) * M := by
    exact Finset.sup'_le _ _ fun i _ => hbound i
  have hMeq0 : M = 0 := by linarith
  intro i
  have : |y i| ≤ 0 := hMeq0 ▸ hleM i
  exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))

-- Connect GC to OMA.S_mo_178616.inverseCoefficient for 6 poles
def poleVec (u : Fin 3 → ℝ) : Fin 6 → ℂ
  | 0 => sC 0 u
  | 1 => sbC 0 u
  | 2 => sC 1 u
  | 3 => sbC 1 u
  | 4 => sC 2 u
  | 5 => sbC 2 u

lemma sbC_eq_star_sC (k : Fin 3) (u : Fin 3 → ℝ) : sbC k u = star (sC k u) := by
  apply Complex.ext <;> simp [sC, sbC]

lemma sC_eq_star_sbC (k : Fin 3) (u : Fin 3 → ℝ) : sC k u = star (sbC k u) := by
  apply Complex.ext <;> simp [sC, sbC]

lemma sbC_sq_sub_sC_sq (k : Fin 3) (u : Fin 3 → ℝ) :
    sbC k u ^ 2 - sC k u ^ 2 = fC k u := by
  apply Complex.ext
  · simp [sC, sbC, fC, sq]
  · simp [sC, sbC, fC, sq]; ring

lemma QC_eq_sq (k l : Fin 3) (u : Fin 3 → ℝ) :
    (sC l u ^ 2 - sC k u ^ 2) * (sbC l u ^ 2 - sC k u ^ 2) = QC k l u := by
  simp only [QC, wC, wbC, sq]

lemma invCoeff_poleVec_even (u : Fin 3 → ℝ) (k : Fin 3) :
    OMA.S_mo_178616.inverseCoefficient (poleVec u) ⟨2 * k.val, by omega⟩ = GC k u := by
  rcases k with ⟨k, hk⟩
  interval_cases k
  · have hset : (Finset.univ.erase (0 : Fin 6)) = {1, 2, 3, 4, 5} := by decide
    change OMA.S_mo_178616.inverseCoefficient (poleVec u) 0 = GC 0 u
    unfold OMA.S_mo_178616.inverseCoefficient
    rw [hset]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
      or_self, not_false_eq_true, Finset.prod_singleton, poleVec]
    rw [GC, other1, other2, ← sbC_sq_sub_sC_sq 0 u, ← QC_eq_sq 0 1 u, ← QC_eq_sq 0 2 u]
    ring
  · have hset : (Finset.univ.erase (2 : Fin 6)) = {0, 1, 3, 4, 5} := by decide
    change OMA.S_mo_178616.inverseCoefficient (poleVec u) 2 = GC 1 u
    unfold OMA.S_mo_178616.inverseCoefficient
    rw [hset]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
      or_self, not_false_eq_true, Finset.prod_singleton, poleVec]
    rw [GC, other1, other2, ← sbC_sq_sub_sC_sq 1 u, ← QC_eq_sq 1 0 u, ← QC_eq_sq 1 2 u]
    ring
  · have hset : (Finset.univ.erase (4 : Fin 6)) = {0, 1, 2, 3, 5} := by decide
    change OMA.S_mo_178616.inverseCoefficient (poleVec u) 4 = GC 2 u
    unfold OMA.S_mo_178616.inverseCoefficient
    rw [hset]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
      or_self, not_false_eq_true, Finset.prod_singleton, poleVec]
    rw [GC, other1, other2, ← sbC_sq_sub_sC_sq 2 u, ← QC_eq_sq 2 0 u, ← QC_eq_sq 2 1 u]
    ring

lemma invCoeff_poleVec_odd (u : Fin 3 → ℝ) (k : Fin 3) :
    OMA.S_mo_178616.inverseCoefficient (poleVec u) ⟨2 * k.val + 1, by omega⟩ = star (GC k u) := by
  have hstar_s : ∀ m, star (sC m u) = sbC m u := fun m => (sbC_eq_star_sC m u).symm
  have hstar_sb : ∀ m, star (sbC m u) = sC m u := fun m => (sC_eq_star_sbC m u).symm
  rcases k with ⟨k, hk⟩
  interval_cases k
  · have hset : (Finset.univ.erase (1 : Fin 6)) = {0, 2, 3, 4, 5} := by decide
    change OMA.S_mo_178616.inverseCoefficient (poleVec u) 1 = star (GC 0 u)
    unfold OMA.S_mo_178616.inverseCoefficient
    rw [hset]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
      or_self, not_false_eq_true, Finset.prod_singleton, poleVec]
    rw [GC, other1, other2, ← sbC_sq_sub_sC_sq 0 u, ← QC_eq_sq 0 1 u, ← QC_eq_sq 0 2 u]
    simp only [star_mul', star_sub, star_pow, hstar_s, hstar_sb]
    ring
  · have hset : (Finset.univ.erase (3 : Fin 6)) = {0, 1, 2, 4, 5} := by decide
    change OMA.S_mo_178616.inverseCoefficient (poleVec u) 3 = star (GC 1 u)
    unfold OMA.S_mo_178616.inverseCoefficient
    rw [hset]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
      or_self, not_false_eq_true, Finset.prod_singleton, poleVec]
    rw [GC, other1, other2, ← sbC_sq_sub_sC_sq 1 u, ← QC_eq_sq 1 0 u, ← QC_eq_sq 1 2 u]
    simp only [star_mul', star_sub, star_pow, hstar_s, hstar_sb]
    ring
  · have hset : (Finset.univ.erase (5 : Fin 6)) = {0, 1, 2, 3, 4} := by decide
    change OMA.S_mo_178616.inverseCoefficient (poleVec u) 5 = star (GC 2 u)
    unfold OMA.S_mo_178616.inverseCoefficient
    rw [hset]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
      or_self, not_false_eq_true, Finset.prod_singleton, poleVec]
    rw [GC, other1, other2, ← sbC_sq_sub_sC_sq 2 u, ← QC_eq_sq 2 0 u, ← QC_eq_sq 2 1 u]
    simp only [star_mul', star_sub, star_pow, hstar_s, hstar_sb]
    ring

lemma poleVec_admissible {u : Fin 3 → ℝ} (hu : ∀ k, 0 < u k) :
    OMA.S_mo_178616.Admissible 3 (poleVec u) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    rcases i with ⟨i, hi⟩
    interval_cases i <;>
      (simp [poleVec, sC, sbC, aR, aQ]; try norm_num)
  · intro i j
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    interval_cases i <;> interval_cases j <;>
      (simp [poleVec, sC, sbC, aR, aQ, OMA.S_mo_178616.realPartBlock]; try norm_num)
  · intro i hi
    have := i.isLt
    omega
  · intro i j _ heven hsucc
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    dsimp only at heven hsucc
    interval_cases i <;> interval_cases j
    all_goals
      try omega
    · exact ⟨by simpa [poleVec, sC] using hu 0, sbC_eq_star_sC 0 u⟩
    · exact ⟨by simpa [poleVec, sC] using hu 1, sbC_eq_star_sC 1 u⟩
    · exact ⟨by simpa [poleVec, sC] using hu 2, sbC_eq_star_sC 2 u⟩

theorem disproof_proof :
    ¬ (∀ p m : ℕ, 0 < p → 2 * m ≤ p →
      ∀ s t : Fin p → ℂ, OMA.S_mo_178616.Admissible m s → OMA.S_mo_178616.Admissible m t →
      (∀ i, (s i).re = (t i).re) → s ≠ t →
      ¬ ∃ σ : ℝ, σ ≠ 0 ∧ ∀ i,
        OMA.S_mo_178616.inverseCoefficient s i = (σ : ℂ) * OMA.S_mo_178616.inverseCoefficient t i) := by
  intro hmain
  obtain ⟨x, hxB, hTx⟩ := exists_fixedPoint_Bbox
  have hAx0 : ∀ i : Fin 6, ∑ l : Fin 6, AR i l * F x l = 0 := fun i => by
    have h := congrFun hTx i
    unfold Tmap at h
    linarith
  have hFx0 : ∀ i : Fin 6, F x i = 0 := AR_injective hAx0
  have hxcoord : ∀ j : Fin 6, |x j - x0R j| ≤ rR := fun j => by
    simpa [Real.dist_eq] using le_trans (dist_le_pi_dist x x0R j) (Metric.mem_closedBall.mp hxB)
  have h0 := hxcoord 0; have h1 := hxcoord 1; have h2 := hxcoord 2
  have h3 := hxcoord 3; have h4 := hxcoord 4; have h5 := hxcoord 5
  simp only [x0R, x0Q, rR, rQ, abs_le] at h0 h1 h2 h3 h4 h5
  have hb_pos : ∀ k : Fin 3, 0 < bVec x k := fun k => by
    fin_cases k <;> simp [bVec] <;> norm_num at * <;> linarith
  have hc_pos : ∀ k : Fin 3, 0 < cVec x k := fun k => by
    fin_cases k <;> simp [cVec] <;> norm_num at * <;> linarith
  have hsig_ne : x 5 ≠ 0 := by norm_num at h5; linarith
  let s := poleVec (bVec x)
  let t := poleVec (cVec x)
  have hs_adm : OMA.S_mo_178616.Admissible 3 s := poleVec_admissible hb_pos
  have ht_adm : OMA.S_mo_178616.Admissible 3 t := poleVec_admissible hc_pos
  have hre : ∀ i : Fin 6, (s i).re = (t i).re := fun i => by
    fin_cases i <;> simp [s, t, poleVec, sC, sbC]
  have hne : s ≠ t := by
    intro heq
    have him := congrArg (fun f => (f 0).im) heq
    simp [s, t, poleVec, sC, bVec, cVec] at him
    norm_num at h2
    linarith
  have hpair : ∀ k : Fin 3, GC k (bVec x) = (x 5 : ℂ) * GC k (cVec x) := fun k => by
    have hre0 : (Fpair k x).re = 0 := by
      fin_cases k
      · exact hFx0 0
      · exact hFx0 2
      · exact hFx0 4
    have him0 : (Fpair k x).im = 0 := by
      fin_cases k
      · exact hFx0 1
      · exact hFx0 3
      · exact hFx0 5
    have hfp0 : Fpair k x = 0 := Complex.ext hre0 him0
    unfold Fpair at hfp0
    exact sub_eq_zero.mp hfp0
  have hinv : ∀ i : Fin 6,
      OMA.S_mo_178616.inverseCoefficient s i = (x 5 : ℂ) * OMA.S_mo_178616.inverseCoefficient t i := by
    intro i
    fin_cases i
    · simpa [s, t] using (invCoeff_poleVec_even (bVec x) 0).trans
        ((hpair 0).trans (congrArg ((x 5 : ℂ) * ·) (invCoeff_poleVec_even (cVec x) 0).symm))
    · have hstar := congrArg star (hpair 0)
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal] at hstar
      simpa [s, t] using (invCoeff_poleVec_odd (bVec x) 0).trans
        (hstar.trans (congrArg ((x 5 : ℂ) * ·) (invCoeff_poleVec_odd (cVec x) 0).symm))
    · simpa [s, t] using (invCoeff_poleVec_even (bVec x) 1).trans
        ((hpair 1).trans (congrArg ((x 5 : ℂ) * ·) (invCoeff_poleVec_even (cVec x) 1).symm))
    · have hstar := congrArg star (hpair 1)
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal] at hstar
      simpa [s, t] using (invCoeff_poleVec_odd (bVec x) 1).trans
        (hstar.trans (congrArg ((x 5 : ℂ) * ·) (invCoeff_poleVec_odd (cVec x) 1).symm))
    · simpa [s, t] using (invCoeff_poleVec_even (bVec x) 2).trans
        ((hpair 2).trans (congrArg ((x 5 : ℂ) * ·) (invCoeff_poleVec_even (cVec x) 2).symm))
    · have hstar := congrArg star (hpair 2)
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal] at hstar
      simpa [s, t] using (invCoeff_poleVec_odd (bVec x) 2).trans
        (hstar.trans (congrArg ((x 5 : ℂ) * ·) (invCoeff_poleVec_odd (cVec x) 2).symm))
  exact hmain 6 3 (by norm_num) (by norm_num) s t hs_adm ht_adm hre hne ⟨x 5, hsig_ne, hinv⟩

end Mo178616

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_178616.main) :=
  Mo178616.disproof_proof
