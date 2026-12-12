import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R3_H3_R1
import Mathlib

/-!
# A lower bound for the logarithmically weighted odd Möbius–totient sum

For every natural number 3000 ≤ x < 10⁹ the negative logarithmic prefix
of μ(j)/φ(j) over odd j ≤ x is at least 61/50. Partial summation separates
the endpoint contribution from an integrated prefix. A finite convolution
and signed bounds for the inverse weights control each term. All interval
and integer computations are checked inside the kernel.

The file also contains the ordinary-prefix proof from OMA #273965. The two
bounds together give the preceding coprimality-filtered sieve inequality.
@mattdax registered both steps and previously verified them computationally.
@zianyan233 supplied the preceding reduction.
https://github.com/lefttosolve2/open-math-agents/pull/263827
https://github.com/lefttosolve2/open-math-agents/pull/206562
https://github.com/lefttosolve2/open-math-agents/pull/273965
-/

namespace OddMobius
noncomputable section
open Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

theorem hyperbola (x : ℕ) (w : ℕ → ℕ → ℝ) :
    (∑ i ∈ Icc 1 x, ∑ j ∈ Icc 1 (x / i), w i j) =
    ∑ n ∈ Icc 1 x, ∑ v ∈ n.divisorsAntidiagonal, w v.1 v.2 := by
  rw [sum_sigma', sum_sigma']
  apply sum_bij (fun (p : (_ : ℕ) × ℕ) _ => (⟨p.1 * p.2, (p.1,p.2)⟩ : (_ : ℕ) × (ℕ × ℕ)))
  · rintro ⟨i,j⟩ h
    obtain ⟨⟨hi, _⟩, hj, hjx⟩ := (show (1 ≤ i ∧ i ≤ x) ∧ 1 ≤ j ∧ j ≤ x / i by simpa using h)
    have hprod : 0 < i*j := Nat.mul_pos hi hj
    simpa [hprod.ne', hprod, Nat.mul_comm i j] using
      (show (1 ≤ i*j ∧ i*j ≤ x) ∧ i*j = i*j ∧ i*j ≠ 0 from
        ⟨⟨hprod, by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hi).mp hjx⟩,rfl,hprod.ne'⟩)
  · intro a _ b _ h
    have hab := congrArg (fun t : (_ : ℕ) × (ℕ × ℕ) => t.2) h
    cases a; cases b; simpa using hab
  · rintro ⟨n, i, j⟩ h
    obtain ⟨hn, hv⟩ := mem_sigma.mp h
    obtain ⟨hij, hne⟩ := Nat.mem_divisorsAntidiagonal.mp hv
    change i*j = n at hij
    subst n
    have hi := Nat.pos_of_ne_zero (left_ne_zero_of_mul hne)
    have hj := Nat.pos_of_ne_zero (right_ne_zero_of_mul hne)
    have hx := (mem_Icc.mp hn).2
    exact ⟨⟨i,j⟩,mem_sigma.mpr ⟨mem_Icc.mpr ⟨hi,(Nat.le_mul_of_pos_right i hj).trans hx⟩,
      mem_Icc.mpr ⟨hj,(Nat.le_div_iff_mul_le hi).mpr (by simpa [Nat.mul_comm] using hx)⟩⟩,rfl⟩
  · intros; rfl

def transform (a F : ℕ → ℝ) (x : ℕ) := ∑ i ∈ Icc 1 x, a i * F (x/i)

theorem transform_comp (a b F : ℕ → ℝ) (x : ℕ) :
    transform a (transform b F) x =
    transform (fun n => ∑ v ∈ n.divisorsAntidiagonal, a v.1 * b v.2) F x := by
  unfold transform
  simp_rw [Finset.mul_sum, ← mul_assoc, Nat.div_div_eq_div_mul]
  rw [hyperbola]
  apply sum_congr rfl
  intro n _
  rw [sum_mul]
  apply sum_congr rfl
  intro v hv
  rw [(Nat.mem_divisorsAntidiagonal.mp hv).1]

def oddInv (n : ℕ) : ℝ := if Odd n then (n : ℝ)⁻¹ else 0

theorem oddInv_mul (i j : ℕ) : oddInv (i*j) = oddInv i * oddInv j := by
  simp only [oddInv,Nat.odd_mul,Nat.cast_mul]
  by_cases a : Odd i <;> by_cases b : Odd j <;> simp [a,b,mul_comm]

def inverseWeight (n : ℕ) : ℝ := (ArithmeticFunction.moebius n : ℝ) * oddInv n

theorem inverse_conv (n : ℕ) :
    (∑ v ∈ n.divisorsAntidiagonal, inverseWeight v.1 * oddInv v.2) = if n=1 then 1 else 0 := by
  have hz := congrArg (fun a : ArithmeticFunction ℝ => a n)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
  rw [ArithmeticFunction.mul_apply] at hz
  calc
    _ = (∑ v ∈ n.divisorsAntidiagonal,
        (ArithmeticFunction.moebius v.1 : ℝ) * (ArithmeticFunction.zeta v.2 : ℝ)) * oddInv n := by
      rw [sum_mul]
      apply sum_congr rfl
      intro v hv
      have hpos := Nat.right_ne_zero_of_mem_divisorsAntidiagonal hv
      rw [← (Nat.mem_divisorsAntidiagonal.mp hv).1, oddInv_mul]
      simp [inverseWeight, ArithmeticFunction.zeta_apply, hpos, mul_assoc]
    _ = _ := by
      simp only [ArithmeticFunction.intCoe_apply,ArithmeticFunction.natCoe_apply] at hz
      rw [hz, ArithmeticFunction.one_apply]
      split_ifs with h <;> simp_all [oddInv]

theorem invert (F : ℕ → ℝ) (x : ℕ) (hx : 0 < x) :
    transform inverseWeight (transform oddInv F) x = F x := by
  rw [transform_comp]
  simp [transform,inverse_conv,hx,Nat.succ_le_iff]

theorem residual_identity (S F : ℕ → ℝ) (x : ℕ) (hx : 0 < x) :
    S x - F x =
    transform inverseWeight (fun t => transform oddInv S t - transform oddInv F t) x := by
  simpa [transform,mul_sub,Finset.sum_sub_distrib] using
    (congrArg₂ (· - ·) (invert S x hx) (invert F x hx)).symm

end
end OddMobius

namespace OddMobius
noncomputable section
open Finset ArithmeticFunction

def g : ArithmeticFunction ℝ := ⟨oddInv, by simp [oddInv]⟩
def f : ArithmeticFunction ℝ :=
  ⟨fun n => if Odd n then (moebius n : ℝ) / n.totient else 0, by simp⟩
def h := f * g
def partialSum (u : ArithmeticFunction ℝ) (x : ℕ) := ∑ i ∈ Icc 1 x, u i

theorem f_mult : IsMultiplicative f := by
  constructor
  · simp [f]
  · intro m n hmn
    change (if Odd (m*n) then (moebius (m*n) : ℝ) / (m*n).totient else 0) =
      (if Odd m then (moebius m : ℝ) / m.totient else 0) *
      (if Odd n then (moebius n : ℝ) / n.totient else 0)
    rw [isMultiplicative_moebius.2 hmn,Nat.totient_mul hmn]
    by_cases hm : Odd m <;> by_cases hn : Odd n <;> simp [Nat.odd_mul,hm,hn,div_mul_div_comm]

theorem g_mult : IsMultiplicative g := ⟨by simp [g,oddInv],fun _ => oddInv_mul _ _⟩
theorem h_mult : IsMultiplicative h := f_mult.mul g_mult

theorem original_sum (x : ℕ) :
    ∑ j ∈ (Ioc 0 x).filter (fun j => j.Coprime 2), (moebius j : ℝ) / j.totient = partialSum f x := by
  rw [sum_filter]
  have e : Ioc 0 x = Icc 1 x := by ext; simp; omega
  simp [partialSum,e,f]

theorem prefix_conv (x : ℕ) : transform oddInv (partialSum f) x = partialSum h x := by
  unfold transform partialSum
  simp_rw [Finset.mul_sum]
  rw [hyperbola]
  have e : h = g * f := mul_comm _ _
  rw [e]
  apply sum_congr rfl
  intro n _
  exact Eq.symm (ArithmeticFunction.mul_apply (f:=g) (g:=f) (n:=n))

theorem weight_powers (p e : ℕ) (hp : p.Prime) :
    h (p^(e+1)) = oddInv (p^(e+1)) +
      (if Odd p then (-1 : ℝ) / (p-1:ℕ) else 0) * oddInv (p^e) := by
  let t := p^(e+1)
  have ht : 0 < t := pow_pos hp.pos _
  let a : ℕ × ℕ := (1,t)
  let b : ℕ × ℕ := (p,p^e)
  have ha : a ∈ t.divisorsAntidiagonal := Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul _,ht.ne'⟩
  have hb : b ∈ t.divisorsAntidiagonal := Nat.mem_divisorsAntidiagonal.mpr ⟨by simp [b,t,pow_succ,mul_comm],ht.ne'⟩
  have hab : a ≠ b := fun hh => hp.ne_one ((congrArg Prod.fst hh).symm)
  have hsub : ({a,b} : Finset _) ⊆ t.divisorsAntidiagonal := by intro q hq; rcases mem_insert.mp hq with hh|hh; exact hh ▸ ha; exact (mem_singleton.mp hh) ▸ hb
  have eqs := sum_subset (f := fun q : ℕ × ℕ => f q.1 * g q.2) hsub
  change (∑ q ∈ t.divisorsAntidiagonal, f q.1 * g q.2) = _
  rw [← eqs]
  · simp [a,b,t,hab,f,g,moebius_apply_prime hp,Nat.totient_prime hp]
  · intro q hq hn
    have hprod := (Nat.mem_divisorsAntidiagonal.mp hq).1
    obtain ⟨i,hi,hqi⟩ := (Nat.dvd_prime_pow hp).mp (show q.1 ∣ p^(e+1) from ⟨q.2,hprod.symm⟩)
    have hi0 : i ≠ 0 := by
      rintro rfl
      simp only [pow_zero] at hqi
      have : q=b ∨ q=a := Or.inr (Prod.ext hqi (by simpa [hqi,a] using hprod))
      simp_all
    have hi1 : i ≠ 1 := by
      rintro rfl
      simp only [pow_one] at hqi
      have hh : q.2 = p^e := Nat.eq_of_mul_eq_mul_left hp.pos (by simpa [hqi,t,pow_succ,mul_comm] using hprod)
      exact hn (by simp [show q=b from Prod.ext hqi hh])
    have hmu : moebius q.1 = 0 := by rw [hqi,moebius_apply_prime_pow hp hi0,if_neg hi1]
    simp [f,hmu]

theorem residual_formula (F : ℕ → ℝ) {x : ℕ} (hx : 0 < x) :
    partialSum f x - F x =
      transform inverseWeight (fun t => partialSum h t - transform oddInv F t) x := by
  simpa only [prefix_conv] using residual_identity (partialSum f) F x hx

end
end OddMobius

namespace OddMobius
noncomputable section
open Finset

theorem sum_split (w : ℕ → ℝ) {l u : ℕ} (h : l ≤ u) :
    (∑ k ∈ Icc 1 u, w k) = (∑ k ∈ Icc 1 l, w k) + ∑ k ∈ Ioc l u, w k := by
  have he : Icc 1 u = Icc 1 l ∪ Ioc l u := by ext; simp; omega
  rw [he,sum_union]
  exact disjoint_left.mpr fun k hk hk' => (mem_Ioc.mp hk').1.not_ge (mem_Icc.mp hk).2

theorem dyadic_unit {m : ℕ} :
    (∑ k ∈ Ioc (m/2) m, (k : ℝ)⁻¹) ≤ 1 := by
  let d := m/2+1
  have hd : 0 < (d:ℝ) := by dsimp [d]; positivity
  have hcard : (Ioc (m/2) m).card ≤ d := by rw [Nat.card_Ioc]; dsimp [d]; omega
  calc
    _ ≤ ∑ _k ∈ Ioc (m/2) m, (d:ℝ)⁻¹ := by
      apply sum_le_sum
      intro k hk
      exact inv_anti₀ hd (by exact_mod_cast (mem_Ioc.mp hk).1)
    _ ≤ (d:ℝ) * (d:ℝ)⁻¹ := by
      simp only [sum_const,nsmul_eq_mul]
      gcongr
    _ = 1 := mul_inv_cancel₀ hd.ne'

theorem dyadic_abs (w : ℕ → ℝ) (b : ℕ → ℝ) (x y t : ℕ)
    (hb : ∀ i < t, 0 ≤ b i)
    (hbound : ∀ i < t, ∀ k ∈ Ioc ((x/(y*2^i))/2) (x/(y*2^i)),
      |w k| ≤ b i * (k:ℝ)⁻¹) :
    |∑ k ∈ Icc 1 (x/y), w k| ≤
      (∑ i ∈ range t, b i) + |∑ k ∈ Icc 1 (x/(y*2^t)), w k| := by
  induction t with
  | zero => simp
  | succ t ih =>
    specialize ih (fun i hi => hb _ (by omega)) (fun i hi => hbound _ (by omega))
    let m := x/(y*2^t)
    have hm : x/(y*2^(t+1)) = m/2 := by simp [m,pow_succ,Nat.mul_assoc,Nat.div_div_eq_div_mul]
    have hone : |∑ k ∈ Ioc (m/2) m, w k| ≤ b t := calc
      _ ≤ ∑ k ∈ Ioc (m/2) m, |w k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Ioc (m/2) m, b t*(k:ℝ)⁻¹ := sum_le_sum (hbound t (by omega))
      _ ≤ b t := by
        rw [← mul_sum]
        simpa using mul_le_mul_of_nonneg_left (dyadic_unit (m:=m)) (hb t (by omega))
    have hh := abs_add_le (∑ k ∈ Icc 1 (m/2), w k) (∑ k ∈ Ioc (m/2) m,w k)
    rw [← sum_split w (Nat.div_le_self _ 2)] at hh
    change |∑ k ∈ Icc 1 (x/y),w k| ≤ _ + |∑ k ∈ Icc 1 m,w k| at ih
    rw [hm,sum_range_succ]
    linarith

theorem dyadic_quotient {x y k : ℕ} (hy : 0 < y) (hk : k ∈ Ioc ((x/y)/2) (x/y)) :
    y ≤ x/k ∧ x/k < y*2 := by
  obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hk
  have hkpos : 0 < k := by omega
  constructor
  · exact (Nat.le_div_iff_mul_le hkpos).mpr (by simpa [mul_comm] using (Nat.le_div_iff_mul_le hy).mp hhi)
  · by_contra! h
    have hh := (Nat.le_div_iff_mul_le hkpos).mp h
    have hdiv : k*2 ≤ x/y := (Nat.le_div_iff_mul_le hy).mpr (by simpa [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using hh)
    omega

end
end OddMobius

namespace OddMobius
noncomputable section
open Finset Real

def G (n : ℕ) : ℝ := ∑ i ∈ Icc 1 n, oddInv i
def harmonicConstant : ℝ := (eulerMascheroniConstant + log 2)/2

theorem G_succ (n : ℕ) : G (n+1) = G n + oddInv (n+1) :=
  sum_Icc_succ_top (by omega) _

theorem G_even (r : ℕ) :
    G (2*r) = (harmonic (2*r) : ℝ) - (harmonic r : ℝ)/2 := by
  induction r with
  | zero => simp [G]
  | succ r ih =>
    rw [show 2*(r+1)=2*r+1+1 by omega,G_succ,G_succ,ih,harmonic_succ (2*r+1),harmonic_succ (2*r),harmonic_succ r]
    have hodd : Odd (2*r+1) := ⟨r,rfl⟩
    have heven : ¬ Odd (2*r+1+1) := by rw [Nat.odd_iff]; omega
    simp only [oddInv,if_pos hodd,if_neg heven,Rat.cast_add,Rat.cast_inv,Rat.cast_natCast]
    push_cast
    field_simp; ring

theorem log_ratio {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    log b - log a ≤ (b-a)/a := by
  rw [← log_div (ha.trans_le hab).ne' ha.ne']
  convert log_le_sub_one_of_pos (div_pos (ha.trans_le hab) ha) using 1
  field_simp

theorem harmonic_error (n : ℕ) (hn : 0 < n) :
    0 ≤ (harmonic n : ℝ)-log n-eulerMascheroniConstant ∧
    (harmonic n : ℝ)-log n-eulerMascheroniConstant ≤ 1/n := by
  have hl := (eulerMascheroniConstant_lt_eulerMascheroniSeq' n).le
  have hu := (eulerMascheroniSeq_lt_eulerMascheroniConstant n).le
  simp only [eulerMascheroniSeq',if_neg hn.ne',eulerMascheroniSeq] at hl hu
  have hd := log_ratio (by exact_mod_cast hn) (show (n:ℝ) ≤ n+1 by linarith)
  simp only [add_sub_cancel_left] at hd
  constructor <;> linarith

theorem G_even_error (r : ℕ) (hr : 0 < r) :
    |G (2*r)-log (2*r:ℝ)/2-harmonicConstant| ≤ 1/(2*r:ℝ) := by
  have h1 := harmonic_error r hr
  have h2 := harmonic_error (2*r) (by omega)
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  push_cast at h2
  rw [log_mul (by norm_num) hr'.ne'] at h2 ⊢
  rw [G_even,abs_le]
  unfold harmonicConstant
  have he : 1/(2*(r:ℝ)) = (1/r)/2 := by ring
  rw [he] at h2 ⊢
  constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]

theorem G_error (n : ℕ) (hn : 0 < n) :
    |G n-log n/2-harmonicConstant| ≤ (3/2 : ℝ)/n := by
  let r := (n+1)/2
  have hr : 0 < r := by dsimp [r]; omega
  have hlow : n ≤ 2*r := by dsimp [r]; omega
  have hhigh : 2*r ≤ n+1 := by dsimp [r]; omega
  have hEq : G n = G (2*r) := by
    rcases hlow.eq_or_lt with he|h
    · rw [he]
    · have he : 2*r = n+1 := by omega
      have ev : ¬ Odd (n+1) := by rw [← he,Nat.odd_iff]; omega
      rw [he,G_succ]; simp [oddInv,ev]
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hl' : (n:ℝ) ≤ 2*r := by exact_mod_cast hlow
  have hu' : 2*(r:ℝ) ≤ n+1 := by exact_mod_cast hhigh
  have loglo := log_le_log hn' hl'
  have loghi := log_ratio hn' hl'
  have ratio : (2*(r:ℝ)-n)/n ≤ 1/n := by gcongr; linarith
  have hstep := (abs_le.mp (G_even_error r hr))
  have hre : 1/(2*(r:ℝ)) ≤ 1/n := by gcongr
  rw [hEq,abs_le]
  have hthree : (3/2:ℝ)/(n:ℝ) = 1/n+(1/n)/2 := by ring
  rw [hthree]
  constructor <;> linarith [hstep.1,hstep.2]

end
end OddMobius

namespace OddMobius
noncomputable section
open Finset ArithmeticFunction

def truncated (Y : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ Y then f n else if n=Y+1 then -partialSum f Y else 0, by simp⟩

theorem truncate_small (Y x : ℕ) (hx : x ≤ Y) : partialSum (truncated Y) x = partialSum f x := by
  apply sum_congr rfl
  intro k hk
  simp [truncated, (mem_Icc.mp hk).2.trans hx]

theorem truncate_large (Y x : ℕ) (hx : Y < x) : partialSum (truncated Y) x = 0 := by
  have h₀ : partialSum (truncated Y) (Y+1) = 0 := by
    unfold partialSum
    rw [sum_Icc_succ_top (by omega)]
    change partialSum (truncated Y) Y + _ = _
    rw [truncate_small _ _ le_rfl]
    simp [truncated]
  unfold partialSum at *
  rw [sum_split _ (show Y+1 ≤ x by omega),h₀,zero_add]
  apply sum_eq_zero
  intro k hk
  obtain ⟨hlt,_⟩ := mem_Ioc.mp hk
  simp [truncated,show ¬k≤Y by omega,show k≠Y+1 by omega]

theorem switch (u v : ArithmeticFunction ℝ) (x : ℕ) :
    transform u (partialSum v) x = partialSum (u*v) x := by
  unfold transform partialSum
  simp_rw [Finset.mul_sum]
  rw [hyperbola]
  exact sum_congr rfl fun n _ => Eq.symm (ArithmeticFunction.mul_apply (f:=u) (g:=v) (n:=n))

def model (Y x : ℕ) := ∑ d ∈ Icc 1 (Y+1), truncated Y d * G (x/d)
def residual (Y x : ℕ) := partialSum h x - model Y x

theorem model_transform (Y x : ℕ) : model Y x = transform oddInv (partialSum (truncated Y)) x := by
  change _ = transform g (partialSum (truncated Y)) x
  rw [switch,mul_comm,← switch]
  change _ = ∑ d ∈ Icc 1 x, truncated Y d * G (x/d)
  let S := Icc 1 (max x (Y+1))
  have ext1 (q : ℕ) (le : q ≤ max x (Y+1)) (off : ∀ d, q < d → truncated Y d*G (x/d)=0) :
      (∑ d ∈ Icc 1 q,truncated Y d*G (x/d)) = ∑ d ∈ S,truncated Y d*G (x/d) := by
    apply sum_subset (fun d hd => mem_Icc.mpr ⟨(mem_Icc.mp hd).1,(mem_Icc.mp hd).2.trans le⟩)
    intro d hd hq
    exact off d (by have := (mem_Icc.mp hd).1; simp_all)
  unfold model
  rw [ext1 (Y+1) (le_max_right _ _) (by
        intro d hd; simp [truncated,show ¬d≤Y by omega,show d≠Y+1 by omega]),
      ext1 x (le_max_left _ _) (by intro d hd; simp [Nat.div_eq_of_lt hd,G])]

theorem residual_vanish (Y x : ℕ) (hx : x ≤ Y) : residual Y x = 0 := by
  rw [residual,model_transform,← prefix_conv,sub_eq_zero]
  unfold transform
  apply sum_congr rfl
  intro k _
  rw [truncate_small _ _ ((Nat.div_le_self _ _).trans hx)]

theorem original_of_bands (Y x t : ℕ) (hY : 0 < Y) (hxy : Y < x) (hstop : x < Y*2^t)
    (b : ℕ → ℝ) (hb : ∀ i < t, 0 ≤ b i)
    (bounds : ∀ i < t, ∀ z, Y*2^i ≤ z → z < Y*2^(i+1) → z ≤ x → |residual Y z| ≤ b i) :
    partialSum f x ≤ ∑ i ∈ range t,b i := by
  have hx := hY.trans hxy
  let w := fun k => inverseWeight k * residual Y (x/k)
  have hsum : partialSum f x = ∑ k ∈ Icc 1 (x/Y),w k := by
    have hi := residual_formula (partialSum (truncated Y)) hx
    rw [truncate_large Y x hxy,sub_zero] at hi
    rw [hi]
    simp_rw [← model_transform]
    change (∑ k ∈ Icc 1 x,w k) = _
    symm
    apply sum_subset (fun k hk => mem_Icc.mpr ⟨(mem_Icc.mp hk).1,(mem_Icc.mp hk).2.trans (Nat.div_le_self _ _)⟩)
    intro k hk hn
    have hk0 := (mem_Icc.mp hk).1
    have hgt : x/Y < k := by simp_all
    have hsm : x/k < Y := by
      by_contra! hh
      apply hgt.not_ge
      exact (Nat.le_div_iff_mul_le hY).mpr (by simpa [mul_comm] using (Nat.le_div_iff_mul_le hk0).mp hh)
    simp [w,residual_vanish Y _ hsm.le]
  have d := dyadic_abs w b x Y t hb (by
    intro i hi k hk
    obtain ⟨lo,up⟩ := dyadic_quotient (Nat.mul_pos hY (pow_pos (by decide) _)) hk
    have hpos := (mem_Ioc.mp hk).1
    have hs := bounds i hi (x/k) lo (by simpa [pow_succ,Nat.mul_assoc] using up) (Nat.div_le_self _ _)
    have hm : |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=k)
    have hw : |inverseWeight k| ≤ (k:ℝ)⁻¹ := by
      unfold inverseWeight
      rw [abs_mul]
      by_cases hk' : Odd k
      · simp only [oddInv,if_pos hk',abs_inv,abs_of_nonneg (show (0:ℝ) ≤ (k:ℝ) from Nat.cast_nonneg k)]
        simpa using mul_le_mul_of_nonneg_right hm (inv_nonneg.mpr (Nat.cast_nonneg k))
      · simp [oddInv,hk']
    rw [abs_mul,mul_comm (b i)]
    exact mul_le_mul hw hs (abs_nonneg _) (inv_nonneg.mpr (Nat.cast_nonneg k)))
  rw [hsum]
  exact (le_abs_self _).trans (by simpa [Nat.div_eq_of_lt hstop] using d)

end
end OddMobius

namespace OddMobius
noncomputable section
open Real

theorem scale_harmonic {t q b : ℕ} (hq : 0 < q) (lo : q*2^b ≤ t) (hi : t < (q+1)*2^b) :
    |G t - (G q + (b:ℝ) * log 2 / 2)| ≤ 4/(q:ℝ) := by
  have hb : 0 < (2:ℕ)^b := pow_pos (by decide) _
  have hqt : q ≤ t := (Nat.le_mul_of_pos_right q hb).trans lo
  have ht : 0 < t := hq.trans_le hqt
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have hbr : (0:ℝ) < (2:ℝ)^b := by positivity
  have hle : (q:ℝ)*2^b ≤ t := by exact_mod_cast lo
  have hhi : (t:ℝ) ≤ ((q:ℝ)+1)*2^b := by exact_mod_cast hi.le
  have loglo := log_le_log (mul_pos hqr hbr) hle
  have loghi := log_ratio (mul_pos hqr hbr) hle
  have ratio : ((t:ℝ)-q*2^b)/(q*2^b) ≤ 1/q := by
    rw [div_le_div_iff₀ (mul_pos hqr hbr) hqr]
    nlinarith [mul_nonneg (sub_nonneg.mpr hhi) hqr.le]
  have e1 := abs_le.mp (G_error t ht)
  have e2 := abs_le.mp (G_error q hq)
  have htq : (3/2:ℝ)/(t:ℝ) ≤ (3/2:ℝ)/q := by gcongr
  have hhi' := loghi.trans ratio
  rw [log_mul hqr.ne' hbr.ne',log_pow] at loglo hhi'
  rw [abs_le]
  have hpos := one_div_pos.mpr hqr
  simp only [div_eq_mul_inv] at e1 e2 htq hhi' hpos ⊢
  constructor <;> linarith [e1.1,e1.2,e2.1,e2.2]

theorem scaled_box {t q b : ℕ} {l u : ℝ} (hq : 0 < q) (lo : q*2^b ≤ t)
    (hi : t < (q+1)*2^b) (hl : l ≤ G q) (hu : G q ≤ u) :
    l + b*(6931471803 / 20000000000 : ℝ) - 4/q ≤ G t ∧
    G t ≤ u + b*(6931471808 / 20000000000 : ℝ) + 4/q := by
  have he := abs_le.mp (scale_harmonic hq lo hi)
  have hl2 : (6931471803/20000000000 : ℝ) ≤ log 2/2 := by linarith only [log_two_gt_d9]
  have hu2 : log 2/2 ≤ (6931471808/20000000000 : ℝ) := by linarith only [log_two_lt_d9]
  constructor <;> linarith [he.1,he.2,mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg b),
    mul_le_mul_of_nonneg_left hu2 (Nat.cast_nonneg b)]

end
end OddMobius

namespace OddMobius
open Finset
def Q : ℕ := 1099511627776

structure Box where
  low : ℤ
  high : ℤ
deriving Inhabited, DecidableEq

def Box.zero : Box := ⟨0,0⟩
def Box.plus (a b : Box) : Box := ⟨a.low+b.low,a.high+b.high⟩
def Box.neg (a : Box) : Box := ⟨-a.high,-a.low⟩
def Box.round (a : ℚ) : Box := ⟨⌊a*Q⌋,⌈a*Q⌉⟩
def Box.Fits (a : Box) (x : ℝ) := (a.low:ℝ) ≤ x*Q ∧ x*Q ≤ a.high

theorem Box.round_fits (x : ℚ) : (Box.round x).Fits (x:ℝ) := by
  constructor
  · simpa [round] using (show (⌊x*Q⌋:ℝ) ≤ ((x*Q:ℚ):ℝ) by exact_mod_cast Int.floor_le (x*Q))
  · simpa [round] using (show ((x*Q:ℚ):ℝ) ≤ (⌈x*Q⌉:ℝ) by exact_mod_cast Int.le_ceil (x*Q))

theorem Box.zero_fits : Box.zero.Fits 0 := by norm_num [Fits,zero]
theorem Box.plus_fits {a b : Box} {x y : ℝ} (ha : a.Fits x) (hb : b.Fits y) :
    (a.plus b).Fits (x+y) := by
  unfold Fits plus at *
  push_cast
  constructor <;> linarith [ha.1,hb.1,ha.2,hb.2]
theorem Box.neg_fits {a : Box} {x : ℝ} (ha : a.Fits x) : a.neg.Fits (-x) := by
  unfold Fits neg at *
  push_cast
  constructor <;> linarith [ha.1,ha.2]

def smallG : ℕ → Box
  | 0 => .zero
  | k+1 => (smallG k).plus (if (k+1)%2=1 then .round ((k+1:ℚ)⁻¹) else .zero)

theorem smallG_fits (k : ℕ) : (smallG k).Fits (G k) := by
  induction k with
  | zero => simpa [smallG,G] using Box.zero_fits
  | succ k ih =>
    rw [smallG,G_succ]
    apply Box.plus_fits ih
    by_cases ho : (k+1)%2=1
    · simp only [if_pos ho,oddInv,if_pos (Nat.odd_iff.mpr ho)]
      simpa using Box.round_fits ((k+1:ℚ)⁻¹)
    · simp [ho,oddInv,Nat.odd_iff,Box.zero_fits]

def normG (get : ℕ → Box) (t : ℕ) : Box :=
  if t ≤ 262144 then get t else
  let b := Nat.log2 ((t-1)/262144)+1
  let q := t/(2^b)
  if q=0 ∨ 262144 < q then smallG t else
  let g := get q
  let eps := (Box.round (4/(q:ℚ))).high
  ⟨g.low + b * (Box.round (6931471803/20000000000)).low - eps,
   g.high + b * (Box.round (6931471808/20000000000)).high + eps⟩

theorem normG_fits (get : ℕ → Box) (ok : ∀ k ≤ 262144, (get k).Fits (G k)) (t : ℕ) :
    (normG get t).Fits (G t) := by
  by_cases ht : t ≤ 262144
  · simpa [normG,ht] using ok t ht
  let b := Nat.log2 ((t-1)/262144)+1
  let q := t/(2^b)
  change (if t ≤ 262144 then get t else if q=0 ∨ 262144 < q then smallG t else _).Fits (G t)
  rw [if_neg ht]
  by_cases hq : q=0 ∨ 262144 < q
  · rw [if_pos hq]; exact smallG_fits t
  rw [if_neg hq]
  obtain ⟨hq0,hqc⟩ := not_or.mp hq
  have hqpos := Nat.pos_of_ne_zero hq0
  have hlo : q*2^b ≤ t := Nat.div_mul_le_self _ _
  have hhi : t < (q+1)*2^b := (Nat.div_lt_iff_lt_mul (pow_pos (by decide : 0<2) _)).mp (Nat.lt_succ_self q)
  obtain ⟨hl,hu⟩ := scaled_box hqpos hlo hhi (le_refl (G q)) (le_refl (G q))
  have Qpos : (0:ℝ) < Q := by norm_num [Q]
  obtain ⟨bl,bu⟩ := ok q (by omega)
  have ll : ((Box.round (6931471803/20000000000)).low:ℝ) ≤ (6931471803/20000000000:ℝ)*Q := by
    simpa using (Box.round_fits (6931471803/20000000000)).1
  have lu : (6931471808/20000000000:ℝ)*Q ≤ ((Box.round (6931471808/20000000000)).high:ℝ) := by
    simpa using (Box.round_fits (6931471808/20000000000)).2
  have ee : (4/(q:ℝ))*Q ≤ ((Box.round (4/(q:ℚ))).high:ℝ) := by
    simpa using (Box.round_fits (4/(q:ℚ))).2
  have jl := mul_le_mul_of_nonneg_left ll (Nat.cast_nonneg (α:=ℝ) b)
  have ju := mul_le_mul_of_nonneg_left lu (Nat.cast_nonneg (α:=ℝ) b)
  change (Box.mk ((get q).low + (b:ℤ) * _ - _) ((get q).high + (b:ℤ) * _ + _)).Fits (G t)
  unfold Box.Fits
  push_cast
  constructor <;> linarith [mul_le_mul_of_nonneg_right hl Qpos.le,mul_le_mul_of_nonneg_right hu Qpos.le]

end OddMobius

namespace OddMobius
open Finset

def Box.term (c l u : Box) : Box :=
  ⟨c.low * (if 0≤c.low then l.low else u.high),
   c.high * (if 0≤c.high then u.high else l.low)⟩

def Box.Fits2 (a : Box) (x : ℝ) := (a.low:ℝ) ≤ x*Q^2 ∧ x*Q^2 ≤ a.high

theorem Box.term_fits {c l u : Box} {a z : ℝ} (hc : c.Fits a) (hz : 0 ≤ z)
    (hl : (l.low:ℝ) ≤ z*Q) (hu : z*Q ≤ (u.high:ℝ)) : (c.term l u).Fits2 (a*z) := by
  have hq : 0 ≤ z*(Q:ℝ) := mul_nonneg hz (Nat.cast_nonneg _)
  have he : a*z*(Q:ℝ)^2 = (a*Q)*(z*Q) := by ring
  obtain ⟨cl,cu⟩ := hc
  unfold term Fits2
  rw [he]
  push_cast
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_right cl hq)
    split_ifs with h
    · exact mul_le_mul_of_nonneg_left hl (by exact_mod_cast h)
    · exact mul_le_mul_of_nonpos_left hu (by exact_mod_cast (le_of_not_ge h))
  · apply le_trans (mul_le_mul_of_nonneg_right cu hq)
    split_ifs with h
    · exact mul_le_mul_of_nonneg_left hu (by exact_mod_cast h)
    · exact mul_le_mul_of_nonpos_left hl (by exact_mod_cast (le_of_not_ge h))

theorem G_nonneg (t : ℕ) : 0 ≤ G t := by
  apply sum_nonneg
  intro k _
  unfold oddInv; split_ifs <;> positivity

theorem G_mono : Monotone G := by
  apply monotone_nat_of_le_succ
  intro n; rw [G_succ]
  apply le_add_of_nonneg_right
  unfold oddInv; split_ifs <;> positivity

def sumCell (Y lo hi : ℕ) (coefs get : ℕ → Box) : Box :=
  let term := fun d => (coefs d).term (get (lo/d)) (get (hi/d))
  ⟨∑ d ∈ Icc 1 (Y+1),(term d).low,∑ d ∈ Icc 1 (Y+1),(term d).high⟩

theorem sumCell_fits (Y lo hi x : ℕ) (hl : lo ≤ x) (hu : x ≤ hi) (coefs get : ℕ → Box)
    (hc : ∀ d ∈ Icc 1 (Y+1), (coefs d).Fits (truncated Y d))
    (hg : ∀ t, (get t).Fits (G t)) :
    (sumCell Y lo hi coefs get).Fits2 (model Y x) := by
  have hq : (0:ℝ) ≤ Q := Nat.cast_nonneg _
  have one (d : ℕ) (hd : d ∈ Icc 1 (Y+1)) :=
    Box.term_fits (l:=get (lo/d)) (u:=get (hi/d)) (hc d hd) (G_nonneg (x/d))
      ((hg _).1.trans (mul_le_mul_of_nonneg_right (G_mono (Nat.div_le_div_right hl)) hq))
      ((mul_le_mul_of_nonneg_right (G_mono (Nat.div_le_div_right hu)) hq).trans (hg _).2)
  unfold Box.Fits2 sumCell model
  simp only [Int.cast_sum,Finset.sum_mul]
  exact ⟨sum_le_sum (fun d hd => (one d hd).1),sum_le_sum (fun d hd => (one d hd).2)⟩

end OddMobius

namespace OddMobius
noncomputable section
open Finset

def localFactor (p : ℕ) : ℝ := if p.Prime ∧ p ≠ 2 then 1+1/((p:ℝ)-1)^2 else 1

theorem factor_one_le (p : ℕ) : 1 ≤ localFactor p := by
  unfold localFactor; split_ifs <;> first | exact le_add_of_nonneg_right (by positivity) | rfl

def finiteProduct (m : ℕ) : ℝ := ∏ p ∈ range (m+1), localFactor p

theorem finiteProduct_nonneg (m : ℕ) : 0 ≤ finiteProduct m :=
  prod_nonneg fun p _ => zero_le_one.trans (factor_one_le p)

theorem product_tail {P m : ℕ} (hP : 2 ≤ P) (hPm : P ≤ m) :
    finiteProduct m ≤ finiteProduct P * ((P:ℝ)/(P-1)) * (((m:ℝ)-1)/m) := by
  induction m, hPm using Nat.le_induction with
  | base =>
    have hp : (1:ℝ) < P := by exact_mod_cast hP
    have hp' := (sub_pos.mpr hp).ne'
    have hp0 : (P:ℝ) ≠ 0 := by positivity
    apply le_of_eq
    field_simp
  | succ m hm ih =>
    have hm' : (1:ℝ) < m := by exact_mod_cast (hP.trans hm)
    have hpos : (0:ℝ) < m := by linarith
    have hden : 0 < (m:ℝ)-1 := by linarith
    have hloc : localFactor (m+1) ≤ (m:ℝ)^2/(((m:ℝ)-1)*(m+1)) := by
      unfold localFactor
      split_ifs
      · push_cast
        simp only [add_sub_cancel_right]
        rw [le_div_iff₀ (by positivity)]
        field_simp [hpos.ne']
        nlinarith
      · rw [le_div_iff₀ (by positivity)]; nlinarith
    have hprod : finiteProduct (m+1) = finiteProduct m * localFactor (m+1) := prod_range_succ _ _
    rw [hprod]
    calc
      _ ≤ (finiteProduct P * ((P:ℝ)/(P-1)) * (((m:ℝ)-1)/m)) *
        ((m:ℝ)^2 / (((m:ℝ)-1)*(m+1))) :=
          mul_le_mul ih hloc (zero_le_one.trans (factor_one_le _)) ((finiteProduct_nonneg _).trans ih)
      _ = _ := by push_cast; field_simp; ring

theorem euler_majorant (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (h1 : a 1=1)
    (hmul : ∀ {u v : ℕ}, u.Coprime v → a (u*v)=a u*a v)
    (hlocal : ∀ p : ℕ, p.Prime → HasSum (fun e : ℕ => a (p^e)) (localFactor p))
    (x : ℕ) : ∑ n ∈ Icc 1 x, a n ≤ finiteProduct x := by
  classical
  have hs (p : ℕ) (hp : p.Prime) : Summable (fun e : ℕ => ‖a (p^e)‖) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (ha _)] using (hlocal p hp).summable
  obtain ⟨_,HE⟩ := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    h1 hmul (fun hp => hs _ hp) (x+1)
  let ι := {n // n ∈ Icc 1 x}
  let j : ι ↪ (x+1).smoothNumbers :=
    ⟨fun n => ⟨n.1,Nat.mem_smoothNumbers_of_lt (mem_Icc.mp n.2).1
        (Nat.lt_succ_of_le (mem_Icc.mp n.2).2)⟩,
      fun u v h => Subtype.ext (congrArg (fun n : (x+1).smoothNumbers => n.val) h)⟩
  have hbound := HE.summable.sum_le_tsum ((Icc 1 x).attach.map j) (fun n _ => ha n)
  rw [HE.tsum_eq] at hbound
  simp only [sum_map] at hbound
  change (∑ n ∈ (Icc 1 x).attach, a n.val) ≤ _ at hbound
  rw [Finset.sum_attach] at hbound
  refine hbound.trans_eq ?_
  rw [Nat.primesBelow_eq_filter_range,prod_filter]
  apply prod_congr rfl
  intro p _
  by_cases hp : p.Prime
  · simp [hp,(hlocal p hp).tsum_eq]
  · simp [hp,localFactor]

end
end OddMobius

namespace OddMobius
noncomputable section
open Finset ArithmeticFunction

theorem prime_power_closed {p : ℕ} (hp : p.Prime) (e : ℕ) :
    h (p^(e+1)) = if p = 2 then 0 else -1 / ((p:ℝ)^(e+1)*((p:ℝ)-1)) := by
  rw [weight_powers _ _ hp]
  by_cases h2 : p=2
  · subst p
    have he : ¬Odd (2^(e+1)) := by simp [pow_succ,Nat.odd_mul]
    simp [oddInv,he]
  · have ho := hp.odd_of_ne_two h2
    have hpos : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    have hpowe (k : ℕ) : Odd (p^k) := ho.pow
    simp only [oddInv,if_pos (hpowe _),if_pos ho,if_neg h2,Nat.cast_pow,Nat.cast_sub hp.one_le,Nat.cast_one]
    rw [pow_succ]
    field_simp [(sub_pos.mpr hp1).ne',hpos.ne']
    ring

theorem local_sum (p : ℕ) (hp : p.Prime) :
    HasSum (fun e : ℕ => |h (p^e)|) (localFactor p) := by
  have ho : h 1 = 1 := h_mult.1
  by_cases h2 : p=2
  · subst p
    have eqv : (fun e : ℕ => |h (2^e)|) = fun e => if e=0 then (1:ℝ) else 0 := by
      funext e
      cases e with
      | zero => simp [ho]
      | succ e => simp [prime_power_closed Nat.prime_two e]
    rw [eqv]
    simpa [localFactor] using hasSum_ite_eq (0:ℕ) (1:ℝ)
  · have hgt : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    have hpos : (0:ℝ) < p := by linarith
    have hr : (p:ℝ)⁻¹ < 1 := (inv_lt_one₀ hpos).mpr hgt
    have geom := (hasSum_geometric_of_lt_one (inv_nonneg.mpr hpos.le) hr).mul_right
      ((p:ℝ)⁻¹/((p:ℝ)-1))
    have tail : HasSum (fun e : ℕ => |h (p^(e+1))|) (1/((p:ℝ)-1)^2) := by
      have heq : (fun e : ℕ => |h (p^(e+1))|) = fun e : ℕ => (p:ℝ)⁻¹^e * ((p:ℝ)⁻¹/((p:ℝ)-1)) := by
        funext e
        rw [prime_power_closed hp,if_neg h2,abs_div,abs_of_nonneg (by positivity : 0 ≤ (p:ℝ)^(e+1)*((p:ℝ)-1))]
        simp [pow_succ,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]
      have heq' : (1 - (p:ℝ)⁻¹)⁻¹ * ((p:ℝ)⁻¹/((p:ℝ)-1)) = 1/((p:ℝ)-1)^2 := by
        have hne : 1-(p:ℝ)⁻¹ ≠ 0 := (sub_pos.mpr hr).ne'
        field_simp [hpos.ne',(sub_pos.mpr hgt).ne',hne]
      rw [heq,← heq']
      exact geom
    rw [← hasSum_nat_add_iff' 1]
    simpa [localFactor,hp,h2,ho] using tail

theorem total_mass (x : ℕ) : (∑ n ∈ Icc 1 x, |h n|) ≤ finiteProduct x :=
  euler_majorant _ (fun _ => abs_nonneg _) (by simp [h_mult.1])
    (fun hab => by rw [h_mult.2 hab,abs_mul]) local_sum x

theorem anchored {P m x : ℕ} (hP : 2 ≤ P) (hmx : m ≤ x) :
    |partialSum h x - partialSum h m| ≤
    finiteProduct P * ((P:ℝ)/(P-1)) - ∑ n ∈ Icc 1 m, |h n| := by
  have he (w : ℕ → ℝ) :
      ∑ n ∈ Icc 1 x,w n = (∑ n ∈ Icc 1 m,w n)+∑ n ∈ Ioc m x,w n := by
    have eq : Icc 1 x = Icc 1 m ∪ Ioc m x := by ext; simp; omega
    rw [eq,sum_union]
    exact disjoint_left.mpr fun n hn hn' => (mem_Ioc.mp hn').1.not_ge (mem_Icc.mp hn).2
  let z := max P x
  have hz : P ≤ z := le_max_left _ _
  have hxz : x ≤ z := le_max_right _ _
  have hsmall : (∑ n ∈ Icc 1 x, |h n|) ≤ ∑ n ∈ Icc 1 z, |h n| :=
    sum_le_sum_of_subset_of_nonneg (fun n hn => mem_Icc.mpr ⟨(mem_Icc.mp hn).1,(mem_Icc.mp hn).2.trans hxz⟩) (fun _ _ _ => abs_nonneg _)
  have ha := hsmall.trans (total_mass z)
  rw [he] at ha
  unfold partialSum
  rw [he,add_sub_cancel_left]
  have heul := product_tail hP hz
  have hp : 0 < (P:ℝ)-1 := by
    have hh : (2:ℝ) ≤ P := by exact_mod_cast hP
    linarith
  have hx : 0 < (z:ℝ) := by exact_mod_cast (show 0 < z by omega)
  have hfrac : ((z:ℝ)-1)/z ≤ 1 := by rw [div_le_iff₀ hx]; linarith
  have hfinal := mul_le_mul_of_nonneg_left hfrac (show 0 ≤ finiteProduct P * ((P:ℝ)/(P-1)) from mul_nonneg (finiteProduct_nonneg _) (by positivity))
  linarith [abs_sum_le_sum_abs h (Ioc m x)]

end
end OddMobius

namespace OddMobius
open ArithmeticFunction

def arithRow : ℕ → ℕ → ℚ × ℚ
  | 0, _ => (0,0)
  | fuel+1,n =>
    if n=1 then (1,1) else if n%2=0 then (0,0) else
    let p := n.minFac
    let parts := Nat.maxPowDvdDiv p n
    let r := arithRow fuel parts.2
    ((if parts.1=1 then (-1:ℚ)/(p-1:ℕ) else 0)*r.1, (-1/(p^parts.1*(p-1):ℕ))*r.2)

theorem even_zero (n : ℕ) (hn : n%2=0) : f n=0 ∧ h n=0 := by
  constructor
  · simp [f,Nat.odd_iff,hn]
  · change (∑ q ∈ n.divisorsAntidiagonal, f q.1 * g q.2) = 0
    apply Finset.sum_eq_zero
    intro q hq
    have hh := (Nat.mem_divisorsAntidiagonal.mp hq).1
    have : ¬Odd (q.1*q.2) := by rw [hh,Nat.odd_iff,hn]; decide
    by_cases hq1 : Odd q.1
    · have hq2 : ¬Odd q.2 := fun h => this (hq1.mul h)
      simp [g,oddInv,hq2]
    · simp [f,hq1]

theorem arithRow_spec (d n : ℕ) (hn : n < d) :
    ((arithRow d n).1 : ℝ) = f n ∧ ((arithRow d n).2 : ℝ) = h n := by
  induction d generalizing n with
  | zero => omega
  | succ d ih =>
    by_cases h1 : n=1
    · simp [arithRow,h1,f_mult.1,h_mult.1]
    by_cases he : n%2=0
    · obtain ⟨hf,hh⟩ := even_zero n he; simp [arithRow,h1,he,hf,hh]
    let p := n.minFac
    let k := padicValNat p n
    let s := n.divMaxPow p
    have hp : p.Prime := Nat.minFac_prime h1
    have hpn : p ∣ n := Nat.minFac_dvd _
    have hn0 : n ≠ 0 := by intro hz; simp [hz] at he
    have hp2 : p ≠ 2 := by intro hz; have : 2 ∣ n := hz ▸ hpn; exact he (Nat.dvd_iff_mod_eq_zero.mp this)
    have hk : 0 < k := (Nat.pow_dvd_iff_le_padicValNat hp.ne_one hn0).mp (by simpa using hpn : p^1 ∣ n)
    have hfac : p^k*s=n := Nat.pow_padicValNat_mul_divMaxPow p n
    have hpow : 1 < p^k := one_lt_pow₀ hp.one_lt hk.ne'
    have hspos : 0 < s := by
      by_contra! bad
      have hs0 : s=0 := by omega
      simp [hs0,hn0.symm] at hfac
    have hsn : s < n := by nlinarith [Nat.mul_lt_mul_of_pos_right hpow hspos]
    obtain ⟨hfs,hhs⟩ := ih s (by omega)
    have hcop : (p^k).Coprime s := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_divMaxPow hp.one_lt hn0)).pow_left k
    have fsplit := f_mult.2 hcop
    have hsplit := h_mult.2 hcop
    rw [hfac] at fsplit hsplit
    have fp : f (p^k) = if k=1 then (-1:ℝ)/(p-1:ℕ) else 0 := by
      have hodd : Odd (p^k) := (hp.odd_of_ne_two hp2).pow
      by_cases hk1 : k=1
      · simp [f,hk1,hp.odd_of_ne_two hp2,moebius_apply_prime hp,Nat.totient_prime hp]
      · simp [f,hodd,moebius_apply_prime_pow hp hk.ne',hk1]
    have hpw : h (p^k) = -1/(p^k*(p-1):ℕ) := by
      obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      rw [hj,prime_power_closed hp,if_neg hp2]
      push_cast [Nat.cast_sub hp.one_le]
      rfl
    simp only [arithRow,if_neg h1,if_neg he,Nat.fst_maxPowDvdDiv,Nat.snd_maxPowDvdDiv]
    change (((if k=1 then (-1:ℚ)/(p-1:ℕ) else 0)*(arithRow d s).1 : ℚ):ℝ)=f n ∧
      (((-1/(p^k*(p-1):ℕ))*(arithRow d s).2 : ℚ):ℝ)=h n
    rw [fsplit,hsplit,fp,hpw]
    by_cases hk1 : k=1 <;> simp [hk1,hfs,hhs]

def row (n : ℕ) := arithRow (n+1) n

end OddMobius

namespace OddMobius.Table
open Finset
abbrev Term := ℕ × Box

def localBox (d : ℕ) := Box.round (row d).1
theorem local_fits (d : ℕ) : (localBox d).Fits (f d) := by
  have hh := (arithRow_spec (d+1) d (Nat.lt_succ_self _)).1
  change ((row d).1:ℝ)=f d at hh
  rw [← hh]; exact Box.round_fits _

def span (start : ℕ) : ℕ → List Term
  | 0 => []
  | n+1 => let d := start+n+1
           let b := localBox d
           span start n ++ (if b=.zero then [] else [(d,b)])

theorem span_add (start m n : ℕ) : span start (m+n) = span start m ++ span (start+m) n := by
  induction n with
  | zero => simp [span]
  | succ n ih =>
    rw [show m+(n+1)=(m+n)+1 by omega]
    simp only [span,ih,List.append_assoc,Nat.add_assoc]

theorem span_sum {A : Type*} [AddCommMonoid A] (φ : ℕ → Box → A) (hz : ∀ d,φ d .zero=0)
    (s n : ℕ) : ((span s n).map (fun t => φ t.1 t.2)).sum =
    ∑ d ∈ Ioc s (s+n),φ d (localBox d) := by
  induction n with
  | zero => simp [span]
  | succ n ih =>
    rw [span,List.map_append,List.sum_append,ih,show s+(n+1)=(s+n)+1 by omega,sum_Ioc_succ_top (by omega : s ≤ s+n)]
    by_cases h : localBox (s+n+1)=.zero <;> simp [h,hz]

def sums (rows : List Term) : Box :=
  ⟨(rows.map (fun t => t.2.low)).sum,(rows.map (fun t => t.2.high)).sum⟩
def jump (Y : ℕ) := (sums (span 0 Y)).neg
def coefs (Y d : ℕ) := if d≤Y then localBox d else jump Y
def all (Y : ℕ) := span 0 Y ++ [(Y+1,jump Y)]

theorem sumbox_fits (Y : ℕ) : (sums (span 0 Y)).Fits (partialSum f Y) := by
  have l := span_sum (fun _ (b:Box) => b.low) (fun _ => rfl) 0 Y
  have u := span_sum (fun _ (b:Box) => b.high) (fun _ => rfl) 0 Y
  have e : Ioc 0 Y=Icc 1 Y := by ext a; simp; omega
  simp only [zero_add,e] at l u
  unfold Box.Fits sums
  rw [l,u]
  simp only [partialSum,Int.cast_sum,Finset.sum_mul]
  exact ⟨sum_le_sum (fun i _ => (local_fits i).1),sum_le_sum (fun i _ => (local_fits i).2)⟩

theorem coefs_fits (Y d : ℕ) (hd : d ∈ Icc 1 (Y+1)) : (coefs Y d).Fits (truncated Y d) := by
  by_cases h : d≤Y
  · simpa [coefs,h,truncated] using local_fits d
  · have hh : d=Y+1 := by have := (mem_Icc.mp hd).2; omega
    simpa [coefs,h,jump,truncated,hh] using Box.neg_fits (sumbox_fits Y)

theorem all_sum {A : Type*} [AddCommMonoid A] (φ : ℕ → Box → A) (hz : ∀ d,φ d .zero=0)
    (Y : ℕ) : ((all Y).map (fun t => φ t.1 t.2)).sum =
    ∑ d ∈ Icc 1 (Y+1),φ d (coefs Y d) := by
  rw [all,List.map_append,List.sum_append,span_sum φ hz,sum_Icc_succ_top (by omega)]
  simp only [zero_add,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,coefs,
    show ¬Y+1≤Y by omega,if_false]
  congr 1
  have e : Ioc 0 Y=Icc 1 Y := by ext a; simp; omega
  rw [e]
  exact sum_congr rfl (fun d hd => by rw [if_pos (mem_Icc.mp hd).2])

end OddMobius.Table

namespace OddMobius.Table

/-- Decode the argument, rounded coefficient, and one-bit rounding width of each term. -/
def unpackTerms : ℕ → ℕ → List Term
  | 0, _ => []
  | n+1, word =>
    let d := word % 16384
    let v : ℤ := (((word >>> 14) % 2^42 : ℕ) : ℤ) - 2^41
    (d,⟨v,v+(((word >>> 56) % 2 : ℕ):ℤ)⟩) :: unpackTerms n (word >>> 57)
def chunk0 : List Term := unpackTerms 52 0xbfbefbefbee03fe033333333301ef015555555500ef80ba2e8ba2c073bfb6db6db6c038e038e38e38e01befed097b42580db7f656f1826806bbf555555554034dfd7d7d7d7d019efeb851eb8500cb7f555555554061c071c71c71c02fe0444444444017701c71c71c700b77f45d1745d0059c092492492402ba04000000000156fe7063e70600a77f2df2df2dc04fc0888888888026dfc71c71c710126fe2be2be2b808f81745d1745c045bf83e0f83e0021e05555555550106fddddddddd807b7ee58469ee403bc0e38e38e3801ce066666666600defd89d89d89806a82000000000033bf4de9bd37a017df9e79e79e700aefccccccccc805382aaaaaaaa8027bf1c71c71c6012e0aaaaaaaaa008f066666666600437dddddddddc01fbedb6db6db600edf45d1745d1005f0aaaaaaaaa802b7c71c71c71c0133e000000000008a2000000000003ef555555555001b7999999999800bbaaaaaaaaaa0039c0000000000014c0000000000006c0000000000001
def chunk1 : List Term := unpackTerms 53 0x7f8000000000ffc0253c8253c07edfef9db22d003ef00c7ce0c7c81f3804bda12f680f7bfddddddddc078dfeeca37eec03bf00d20d20d201db80590b216400ebbfdcb08d3dc074dfddddddddd039eff7047dc1181cb7fb78121fb40e3bfdb195e8ee06fe0155555555037700e38e38e381b7805b05b05b00d9c030c30c30c06be01d41d41d40356ff63f63f6381a7805b05b05b00d1c0333333332066e0186186186032f00f83e0f8381937fad40a57e80c7bfd6343eb1a062dfd55555555030eff5555555501837fa9c4b73dc0bfc033333333205de01c71c71c702e70111111111016f7fa4fa4fa4c0b5bfd1fa3f47e059e0234f72c2302c6ff417d05f4015b7f9d4d1bc240a7bf999999998052dfe6b74f032028f00f83e0f838143809d89d89d809fbfcb7cb7cb604ee0222222222026eff258bf258812f7f914c1bacc095c0492492492048e0222222222023f01642c8590811b7f89467e25008bbfc3c3c3c3c044e025ed097b40216ff03f03f03810780c30c30c30081
def chunk2 : List Term := unpackTerms 50 0x2ffaa384b0e82ff8041041041017dbfea53fa94e0bde00c30c30c305e6ffa7e9fa7e82eb80348348348173bfe99e1395a0b7e00e38e38e305b6ffa478225282cf7faaaaaaaa8165c01d41d41d40b1dff45d1745d0586ffa1d6cdfa02bb7fd0a5bbee015bbfd1745d1740ace00da740da70557009249249202a77fcf3cf3cf0151c01f07c1f060a7dff3967f396052f0076b981da8293804bda12f68147c01c71c71c60a1e013521cfb205070075075075027f7fcc26e2d5c13dbfe5be5be5a09cdff2c97f2c904df00a0a0a0a0826b7fca751fca4133c0222222222098e0147ae147a04bf0082082082025b803e0f83e0c12bc0234f72c22093dff1f8fc7e3049700aaaaaaaa82478044444444411fbfc71c71c7008edff179a5384046eff8af8af8a82337fc4a33f128115bfc71c71c70088dff0d4629b7043eff85bb3950021b805d1745d1410bc0276276276084dff05dcd30d041f0097b425ed02067fc00000000101
def chunk3 : List Term := unpackTerms 54 0x3004bda12f683ff7fdfbf7efdc1fdc0147ae147a0fcdff7d73404107df0062b2e43d83eb7fdf19b3eb41f3c01381381380f8e009249249207b6ffbd20644f03d780329161f981e9bfef24df5760f3e00aaaaaaaa0796ff83e0f83e03c78025ed097b41e1bfeedca718a0efe009c09c09c0767006906906903af80295fad4081d5bfee6bac7f60e9dfeeeeeeeee0746ffb912d6fe839f7fdc61f2a481cdbfee08fb8220e4dff1c71c71c071f006d3a06d3838b8028f5c28f41c3bfedb6db6da0e0e00dd67c8a606ff005d1745d1037b7fdaee9fdac1bbbfed4bfb52e0dbe00a57eb50206d6ff6db6db6d83677fda12f68481b1bfecf2e6fec0d7dfeeeeeeeee06b7005b05b05b03577fd8fd8fd8c1a5bfec66e3d3e0d1e00ed7303b506870063e7063e033f802f149902c19dc01e1e1e1e00cddff5f5f5f5f0667005b05b05b032f802d82d82d8193bfeb851eb840c8dfed097b425063effad40a57e831b8034834834818bc01f81f81f80c4e00ba2e8ba2061effab8be054030b7fbbbbbbbb8181
def chunk4 : List Term := unpackTerms 49 0x18020820820827bc013813813813cdff97f97f9709df0038e38e3884eb7fd27d27d24273c00f83e0f82137dff95f466bb09aeffcace213f04d37fccccccccc267bff29d47f28132e0076b981da098eff9e79e79e04c37fe4f6b4ce025fbff258bf25812cdff92687471095f0052bf5a8104ab7fd55555554253bff22983758128e00a72f0539093f003cae7592049b7fe40a7c11424bc00fc0fc0fc123e00853408530917005555555504877fe38e38e38241c0158ed230811edff8d0649a708eeffc64f52ed847380249249248235bff16c69ae0119dff3333333308c70041041041045f7fe28849ab422dbfe38e38e38115e008c08c08c08a70041041041044f7fe1fe1fe1c223c012f684bda110e00b60b60b6087effc3518a6d843b802e05c0b80219c013521cfb210be008888888808570044444444041f7fe09cef53420bbff03f03f02104e00be82fa0b081f00473c1ab6840b80282828280203
def chunk5 : List Term := unpackTerms 55 0x6005e2932050bff00329161f985f77fea712dcf42f9bfed61bed6017bdffa94fea530bd700369d036985e78020c49ba5c2f1bff513cc1e0177e00670b453b0bb7003759f22985d37fe9eb4c97c2e7bfed097b424172dffa732a51d0b8f0031a6031a05c37fe99e139582ddc00c30c30c216ddffa5bae3150b5f004444444405a7801ac5701ac2d1bff4972ceca167e0089ae40890b36ffbbbbbbbb85978018d3018d02c9bff46debc04162e006d3a06d30b0effa6f4de9b8583801948b0fcc2bfbff44c118de15ee008d3dcb080aef00333333330573801dae607682b7bff420a636e159e00690690690ac70047dc11f7055f801e1e1e1e02adbff3fcff3fc155e0090fdbc090aa70038e38e38854f7fe7c3688542a5bff3cf3cf3c150e006d3a06d30a7f0049cd42e2053b801a98ef60429bbfed097b42414cdff555555550a5effce59fce5852b7fe719ad850293c00fc0fc0fc147dff9b7c12d80a36ffa4fa4fa48517801c3f8f01c289bff351a27a0143dff3cf3cf3c0a16ffccf5a1e485077fe66666664281
def chunk6 : List Term := unpackTerms 49 0x1801702e05c037fc009e4cad221bee0056b015ac0de6ffdb040b8e86ef7fdcb08d3dc375bff6b646d221b9dffb586fb580dc700381c0e0706df7fed4bfb52c36dc00a57eb5021b3e00540540540d97002fa0be8286c37fecfe37d5035fbfeeeeeeeee1aedffb39e229c0d6effd9b8396b86b37fecc51ba48355c00a57eb5021a9e007432d63d0d47003a83a83a86977fec72dd2c8347c00c565c87a1a1e0076b981da0cfeffd86cd4b7067b7fec2a266e433bbff608b85ea19bdffb013fb010cd7002b580ad60663801948b0fcc32fc00f2b9d648196dffaf17633d0caeffd7720f350653801e9131abc327bff07c1f07c192e005b05b05b0c8f002c8590b2063f7feb6ac61c431dbfec4ec4ec418de005b05b05b0c670030c30c30862f801f44659e4315bff593de208189e00690690690c47002ecfb9c8061b8016c16c16c30bbfed097b424184dffab1bdadc0c15004000000006077feaaaaaaa8301
def chunk7 : List Term := unpackTerms 53 0x17fe4b17e4b03ffbff7f7f7f7e1fedffbf9f6f260feeffcf3cf3cf07ef7fefcf6e4ac3f5c00c30c30c21f9dffbefbefbe0fc7002302302307df7fe0f83e0f83edc008d3dcb081f5dffa4fa4fa40fa6ffdf19b3eb07cb8014afd6a043e3c00c6980c681f0dffbdcd51320f7f002376948087bb7fe2519f8943dbc00a72f05381ecdffbd4342370f5f00253c825387a77fef368eb043d1c009e4cad221e6dffbc6fe6a90f2effc71c71c707937fef0a120543c7c00aaaaaaaa1e2e00505050500efeffc57c57c5077b80158ed23083bbbff7651bf761dce0067b23a540edf0025ed097b076b7feeae465c03b3c0094f2094e1d7dffba47e5da0eb7003483483487577fee7ee7ee43a9bff333333321d3e0069b4069b0e96ffdcb08d3d87438013813813839bc00d62b80d61ccdffb89c2a630e5f002a02a02a072b7fddddddddc393c009fd809fc1c8dffb7fb7fb70e3effdbd50cff07178016c16c16c389bfefbefbefa1c3e004ec4ec4e0e17002702702707077fe0f83e0f8381
def chunk8 : List Term := unpackTerms 52 0xbff8e063ba823fe0055c7b4f111f7001e573ac908f78011f7047dc479c0086d9054423ae003e0f83e011cf002b580ad608e380121fb781046fc0080808080236dff9e79e79e11aeffe2f34a7088d37ff165c2da0463c007d8c42b2230e0058160581117effe2a3537f88bb80127350b8845bbff2df2df2c22ce004189374b115effe26d0ddc88ab7feaaaaaaa8451bff890f5506227e005987b1a91137002302302308977ff10d148e0449bff1c71c71c223dffc3fc3fc31116ffe1f0078388877ff0e9d774443fbff49f49f4821ee0040c246d410e700214d0214886f8016e1f76b4435c0082082082218dffc2a2ff0a10b7002222222208577fe2be2be28429bff84947d58213dffc22c700f1097002e8ba2e8884780123456788421c009c09c09c20fdffc195b2f4106effe0bb9a61883380178a4c814417bff49f49f4820ae0049cd42e2104f002f5a441188237ff0373ea4840fc0088888888206dffc07f01fc1026ffe02fb86b080f80118118118403
def chunk9 : List Term := unpackTerms 53 0x17ff32e126dc4ffbff99476c5627ee00372a3c5613e7001b4e81b489ef800f2b9d6484f3bff6b0df6b0278e004e04e04e13bf001c71c71c09db7ff2f9e52344ebc009cc8e160274e004189374b139f001eae807a89cb7ff2df2df2c4e1c006f74ae2626fdff9c18f9c11377001d41d41d09b7800e38e38e04d9bff43ad9bf426bdffcafa335d1356ffda12f68489a77ff2adff2ac4cfbff95438b40266e0050505050132effe52f5867898f7fe93e93e904c5c007292cc14261dffca1af2861306ffe4f6b4ce097b800fe03f80c4bbbff49f49f4825ce003a83a83a12df0022222222096b80147ae14784b3bff92c5f92c258e003cae759212bf00226b902209577ff24149e104a9c00a57eb502253e003a83a83a1296ffe45ef98609477fe5be5be584a1bff90ec0a6824ee003dd38ff01266ffd1745d17092b7ff1ff1ff1c493c0083993052248e0054741fab123f00234f72c2091b7ff1e671ae048bc00795ceb24243e003e0f83e01217004444444409077ff1c71c71c481
def chunk10 : List Term := unpackTerms 53 0x17feb50295f857fc00750750742bee0031a6031a15ef002328a7010af37ff447c854c577c00680680682bae00372a3c5615c70019c2d14e8adf8011bb4a40456dc006522c3f22b5e003b5cc0ed15a700239e0d5b0acf7ff420a636c565c006f74ae262b1dffd03bb55d15770023ee08fb8ab77ff4017fd00557c00e38e38e22aae0032e1c9f0154effe7e7e7e78aa3800cd71275054dc00795ceb242a5dffae147ae11527001c71c71c0a8f800d00d00d0545c00924924922a1e003d2263571507001a41a41a0a7f800d62b80d453bc0072f9b65829cdffa2e8ba2e14df001a01a01a0a6b801288b0128531bff9d26ff9c297dffce59fce514a6ffe72359bc0a4f8012b404ad0525c007d119678291e00369d03691486ffd6a052bf0a3f7feeeeeeeec51dbff9ba37ab428ddffcdaa45ff145effe6cb39800a2b8012f684bd8513bff9add3c0c288dffb425ed09143f00261a32020a1b7ff34c99ff050bbff9a3c6c1e284a00400000001416ffe6709fc00a077fe93e93e90501
def chunk11 : List Term := unpackTerms 51 0x600358ae03517feffda12f6848bfb7ff54a9ff545fbc005eface482fce004081020417deffea786e568be7800b60b60b45edbff5c28f5c22f5e002e8ba2e817a6ffea4ca1660bcf80105197f7c5e5c00606060602f1dffbefbefbe1787001756cac20bbb7ff5101067c5dbc00839930522ecdffc1f07c1f175effea099bcb8bab7fec7ec7ec45d3bffa7e9fa7e2e8dffd3e5d073173effe9e3abb38b977ff4ee02c445c9bff6db6db6c2e3e0034034034171700216fcdd80b837ff4dabb6285bfc00618618602dee00381c0e0716e6ffe1a8c5368b6f8010db20a885b5bffa619fc7c2d9e002f7d672416c6ffd55555550b5f7ff4b75c6285adbffa59b032c2d5dffd2ad7fd2169effda12f6848b47800c9a633fc5a1bffa4d9e7122cfe00448d639d1676ffdddddddd8b377ff48f044a4599bffa4367fa42cadffd20ac579164effe8f4d6978b1f7fec7ec7ec458bc006522c3f22c4e003a196b1e161f0018f9c18f8b077ff45d1745c581
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem checkedChunkGroup0 :
    (span 0 128 = chunk0) ∧
    (span 128 128 = chunk1) ∧
    (span 256 128 = chunk2) ∧
    (span 384 128 = chunk3) ∧
    (span 512 128 = chunk4) ∧
    (span 640 128 = chunk5) ∧
    (span 768 128 = chunk6) ∧
    (span 896 128 = chunk7) ∧
    (span 1024 128 = chunk8) ∧
    (span 1152 128 = chunk9) ∧
    (span 1280 128 = chunk10) ∧
    (span 1408 128 = chunk11) := by
  exact ⟨(by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel)⟩
def chunk12 : List Term := unpackTerms 53 0x17ff62459f4467fc0057619f0e33edffb9fb9fb919eeffec366a5b8cf3800c6980c68677bff7df7df7c33ae002b580ad619cf00155555550ce37ff128cfc4866dc0054054054335e003c03c03c19a7001623fa770ccf7ff5fc3e974665bff684bda12331e002a8e4bcd198700178a4c810cbf7ff5ec7a2c865bc00795ceb2432bdffd78bb19e1956ffebbf723c0ca77ff1c71c71c64fbffaeb09874326dffd73e68701926ffeb98b5148c8f7fecade304c645c005fd017f4321dffd70a3d701906ffdddddddd8c7f7ff5bbfd6ec63dbff8af8af8a31de002b580ad618df00182a4a018c6b800cf6474a8631bffad25ddb0317dffbbbbbbbb18b6ffeb3c067d0c57800b19ab5c4629bffac83c014311e003ec621591886ffeb134a378c3f800d20d20d061dc007e07e07e30de00313381ec1866ffeaf7c8ca0c2f800d3680d34613bffab8be054308dffb8c3e549183effead500a90c1b7ff1c71c71c60bbff5f5f5f5e304dffd57fd57f181f001691473a8c0b800b40b40b4601
def chunk13 : List Term := unpackTerms 51 0x5ffdb58c5021bf6ffeda7218a0df7801555555546f9bffb6725a3637be00282828281bd7001bacf9148de77ff6c657a386f1bff9cb3f9ca375e00270270271ba6ffe1a8c5368dcf800ba2e8ba06e5c004e04e04e371e0037eb07dd1b86ffed5c52b60dbf800aec33e1c6ddbffb52fed4a36ce00282828281b5effe07e07e00dab7ff69dc39786d3c005e293204368dffbd65fbd61b3effed2af5fe8d9b8009e4cad206cbc005eb48822363dffda2962bc1b17001c71c71c0d877ff35ba78186c1c005405405435fdffd9f122311aeeffecf2e6fe8d73800a3d70a3c6b5c0072f9b658358e00285acc4b1abeffecd0a3128d5b800e6c2b4486abbff92c5f92c354e002a02a02a1a9effecb3b66d0d477ff656f18246a1bff6db6db6c34fdffd94463401a770014afd6a00d37800e939651c699c005b05b05a34be0030c30c301a570014afd6a00d1f7fefbefbef868dc005bc9805a344e003aef6ca91a1effec5adbc78d0b7ff62a691a8683
def chunk14 : List Term := unpackTerms 49 0x180091a2b3c477fc0055c7b4f03bddffddb94e311de700122a01228eeb7ff7676bb80773bff7df7df7c3b8e00261a32021dbeffeec0f1728edb800a1d13984769c0056b015ac3b3e00340340341d9700123456788ec77ff75270d04761bff8e38e38e3afdffcf3cf3cf1d77001460cbc78eb77ff7469c7d4757bffba21d79a3aadffdcfdcfdc1d46ffee7a1d058e9f7ff07c1f07c74dbffb9c1fd403a5e002c0b02c01d26ffee61fee60e8b800d4173288741bff96f96f9639fe0025ed097b1cf7001a98ef600e777ff71fe55f8737c004bda12f6399e0029b0877d1cc7001ac5701a8e5f8009deb06c872dc005987b1a8395dffc4a33f121ca6ffee180faa8e4f80096a85008725bffb80fbc8e38fe00361296631c770013521cfb0e3780098c3bac4719bffb795a3c8389e0027932b481c3f001b4e81b48e177ff6e5d4c38709c0055555554383e0036cbc5c71c170016e1f76b0e07800a1d13984701
def chunk15 : List Term := unpackTerms 53 0x18008767ab5c7ffc00505050503fee00230230231fe6ffefebe6e08fef7ff1c71c71c7f5bffa4fa4fa43f9e00225917131fc700183c977a8fdf7ff7ebcd81c7edbffbf4e16be3f5e0021ebdbf51f9700186186180fc77ff7df7df7c7e1bffa4fa4fa43efdffc962fc961f76ffefb2902c8fb7800a3d70a3c7d5bffbe878b603e9dffcace213f1f46ffef997f5b8f9f7ff7caa531c7cdc0097b425ec3e5dffdf19b3eb1f2700123456788f8f7ff7c0107fc7c3c0052bf5a803e0e0031a6031a1eff00135dce5f8f7b7ff7b785d2c7bbc00639949ea3dcdffdec448b21ed7001268b37c8f638009c09c09c7afbff81f81f803d6e002468acf11eaf00118118118f53800c907da4c7a7c004763d59c3d2dffd1745d171e8effef3226558f3f7ff796ddd4c79dbff8f01c3f83cde002a3a0fd51e670011bb4a400f2f800cae5d85c795c004f2656903c9e0024e6a1711e46ffef0a12050f1b7ff782c916078bc006614bc363c4e00239e0d5b1e1f00199999998f0780092492490781
def chunk16 : List Term := unpackTerms 52 0xc003f03f03e43ee0020e64c1421ef0010b7e6ec10ef80097b425ec875bff94ea3f94439dffe1a8c53621c7001041041010df800b68d313486dc004c346404435dffe18be55a21a70011d8f56710cb80082082080863c0088888888430dffe1677fe1217efff0b016f790bb7ff3967f39485bbffc2a2ff0a42cdffd27d27d2215efff09dafb690a77ff84cfe130851c005c90a1fc427e0022222222212effe4b17e4b109380086d90544847c0041041040422dffe0f83e0f2106fff0785b3c907f7ff35ba781883dc004e04e04e41ce002ecfb9c820df00113f0e8d106b7ff830cef28833c004e6470b0417dffd6a052bf20b6ffe666666610577ff8273bd4c829bffc12a764e413dffc4a33f122096fff042e3b810477ff81f81f80821c004232aecc40ee002f7d672420670010db20a8902f7ff813ce7bc815bff96f96f96409dffd0eb66fd2046fff01bcf55101f80085bf376080bbff87878786403dffe00ff80320170012b404ad1007800c0300c00801
def chunk17 : List Term := unpackTerms 51 0x5ffd0eb66fd23f6fff1ba6cd291f37ff8da064108f5c003c03c03c479dffcd6e9e0623c6fff1aa715411df8008fb823ec8edc00563b48c2475dffe341926923a7000f00f00f11cf7ff8c9ea5d88e1c0056b015ac46fdffe31aa3712376fff18a0e0211b77ff258bf2588d9c003cae759246bdffda12f6842357000f2b9d6491a37ff5c28f5c08cfc0057619f0e466dffe2df75a5232f000fe03f8091937ff31e975888c7c0049249248462dffe2c4da51230efff15bbd32917f7ff8ac317588bdbff914c1bac45ddffd8fd8fd822e7000f83e0f8116f800b0a59b408b5c003f03f03e459dffe27ab20b22b70011485f0e1157800b19ab5c48a9c004a22c04a453dffe25f5d0c2296ffe72cfe7291477ff892aeffc89fbffc479d69c44de001f3526852267001661ec6a112f80095a02568893bff9e79e79e448e0023023023223f00108cabb3111b7ff5a814afc889c003ec62158443e002d228e752216fff0f47b2e11078008cf008cc881
def chunk18 : List Term := unpackTerms 53 0x17ff7777777497fc003f23056c4bee00288df0ca25eefff2787ed612ef80070fe3c04973bffc9bf937e4b8e003e0f83e025bf000e72ae4712db7ff9339ff9096bbffa4fa4fa44b4e001c8b265a259effed097b4212cb7ff92aea6f495fbffa6f4de9a4aee002246b1ce256efff24d0e8e12b3800a4a9cf1c957bffc91cbaf64aadffdb97530e254efff23e558c129f7ff91daff9094dbffa4fa4fa44a5dffe46ae1d42526ffe79e79e7928b7ff9164060c943c003a68f4964a0dffd8fd8fd824f7000ed7303b1277800a6c21df4939c004104104049bdffe42ef0c924d6ffe5be5be59267800795ceb24931bffc83984ae497dffe410962624aeffeb50295f92537ff44c118dc927bffc7fc7fc6492dffe3f81dc8248effe93e93e912438008ca29c0491fbffc7cb4e9848ee001e1e1e1e2467000f57403d122f80077280770913c003e6a4d0a488e002a721291243f00108cabb3121b8008dda520090bbffc7424598483dffe39ad7a02417001555555512078008e78356c901
def chunk19 : List Term := unpackTerms 51 0x6002675c8b627fefff32e126d93fb7ff684bda109fbbffad40a57e4fcdffe64cb31927defff323c48513eb800810204089f1bffcc6ffcc64f7dffe62d978027af000d73996e93d38006eb3e4509e5bffcc3160ee4f1dffe5fe5fe52767000e5f36cb13af8009c6916989d5c0041465fde4e9e001e829f392747000e38e38e139b8006e5478ac9cbbff9d4d1bc24e4dffe5ce7a5f271f000da740da138b80073fe30049c1c0041cc98284dfe001b65e2e326ef000e00e00e13738009e4cad209b7bffb1fb1fb04dae001cbe6d9626cf0013d5d99193638006e5478ac9afbffcb1021144d6dffe57d19ae26a7000f83e0f8134f8009f747a149a5bffcad92ca24d1dffdb6db6db26870013fb013f933f800706962cc99dbffcaace3764cde00216fcdd8265f000ec2a6fa132b7ff529fd4a4993c00380380384c8dffe534f553263effe6b74f03131b8007d8c42b098bbffca482f004c4dffe518cd2226170010db20a89307800a1d13984981
def chunk20 : List Term := unpackTerms 52 0xbffcf33a85053fdffd1fa3f4729f6fff3c841ab94f7800725f9beca79bffb0d9a96e53bdffe7827cbf29d6fff3ba330214df80069069068a6dbffa94fea52535dffdddddddd29a6fff3b0c1e014cf80093efd1c4a65bffceb00f68531dffe75346f02987000e72ae4714bb8006d3a06d0a5bc004a4dc96e52cdffe73b6785295f00129e412994a78006988736ca51bffbefbefbe527dffdddddddd292efff38cd6c2949380095a02568a47c0037128036522e001a01a01a290f000d00d00d147f7ff9bf1ee04a3dbffcde561da51ce001f6310ac28deffeb50295f946b8007572b200a33bffcdbe096c518dffd5fd5fd528bf000fc0fc0f945b8006b15c068a2bc003531dec0513dffd05f417d288efff35ba78194437ff9ac93ddca1fc004c0720aa50ee001b951e2b286effee30f95214338006a63bd80a15bffcd285106509e002630eeb12847000d5200d5141b800991f1a50a0bc003bafcbc6504e001b4e81b4281f000e1fc78094078006f74ae24a01
def chunk21 : List Term := unpackTerms 51 0x6001d272ca32bff000c30c30c15fb8008c08c08cafbc00369d036857be00333333332bd6fff44e34fd95e77ffa2608c6caf1bffd11f2152576dffdf7df7df2baefff441549915cf7ffa1f96388ae5c00469ee584571e001d77b6542b87000dca8f1595b77ffa1915650ad9c0031209faa56ae001948b0fc2b4effec7ec7ec15a37ffa139f014acfbffb9fb9fb8566e001a36e2eb2b27000c6980c6958f8008ec7ab38ac5bffbefbefbe561dffe82fa0be2b06ffeafeafea957f7ffa09b0418abdc0031a6031a55de001a01a01a2adefff40a76d8156b7ff6027f600ab3bffc1f07c1e558e001e01e01e2abf0012012012155b7ff9ff9ff9caabbffcff3fcfe554e001c26b5392a8f001215798015437ff9f8d77fca9fbffc3518a6c54edffd27d27d22a6efff3eadaff15337ff9f4494e0a97bffcf8ffcf8549e001e573ac92a46ffec4ec4ec151f8006522c3f0a8dbffcf6b385c545dffd8fd8fd82a26fff3d3e00c150b7ff9e79e79ca81
def chunk22 : List Term := unpackTerms 51 0x60017d05f412df6fff4d8ca2696f77ff6b0df6b0b79c0037eb07dc5bbe001a217ae52dd70010c9714f96e78005d9f7390b71bffd33451e45b7e001756cac22daf000bd2318016d37ff61b352dcb67bffd30cfe3e5b2dffe07e07e02d8f0010e4065596c38005d9f7390b5fbffd2ed56445aedffdeb2fdeb2d66fff4b55ebe16af80087af6fd4b55c00313381ec5a9dffe95ec32e2d46ffeaaaaaaa969f800640e11f8b4dbffd29560ae5a3e001c71c71c2d17000bd2318016837ffa4ea1e3cb3fbffafafafae59ee001845c8a02cd7000bdf59c916677ff53896e78b31c00358ae034597dffe915d72e2cb7001135c81116577ffa4367fa4b29c00397cdb2c593dffe90141ee2c8efff0d4629b16437ff684bda10b1fc0039b0ad1258edffe8f0afd42c6f001151b9a3963380062b2e43cb17bffd1c8651858adffe8dbd7802c47000c4ce07b161f7ff6b0df6b0b0dc0033333332585e0022dc0d122c1efff0d4629b160b7ffa2f9a410b03
def chunk23 : List Term := unpackTerms 54 0x3000b19ab5c17ff7ffaa7fea9cbfbc00358ae0345fce00202020202fdefff54a9ff517eb7ff91ab8750bf3c00406090d85f8dffe2519f892fbf000b25449d17db7ffa9fea7f8be9c002f7d67245f3e0030c30c302f97000b81702e17c77ffa9c4b73cbe1c0040c246d45efdffea69e8632f77000d84a59897b78006522c3f0bd7c002f1499025eae00208208202f4efff528274e179f7ff73f73f70bcdbffd491e5de5e5e001966cc012f27000b751468978b7ffa8e8b240bc3bffb9611a7a5e0e0016c16c162eff000da740da177b800b60b60b4bbbbffd44f30785dcdffea23dd292edf000db2f17197678005b05b058bb1c0041cc98285d7e0016f260162eaeffeb50295f97538005d5b2b08ba7c00308b91405d2e0017f405fd2e8700108cabb3173b7ffa7bc6c40b9bbffd3d6992e5ccdffdc896b7f2e5f000dd67c8a172b7ffa77f651cb93c0030e84f785c7dffe9d45a112e36ffeb1a1f5897177ffa732a51cb89c00305494025c3e00215e5ee42e17000d00d00d17077ff86a314d8b81
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem checkedChunkGroup1 :
    (span 1536 128 = chunk12) ∧
    (span 1664 128 = chunk13) ∧
    (span 1792 128 = chunk14) ∧
    (span 1920 128 = chunk15) ∧
    (span 2048 128 = chunk16) ∧
    (span 2176 128 = chunk17) ∧
    (span 2304 128 = chunk18) ∧
    (span 2432 128 = chunk19) ∧
    (span 2560 128 = chunk20) ∧
    (span 2688 128 = chunk21) ∧
    (span 2816 128 = chunk22) ∧
    (span 2944 128 = chunk23) := by
  exact ⟨(by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel)⟩
def chunk24 : List Term := unpackTerms 52 0xc002fe80bfa63fe001596179c31f7000ab5600a98f37ffadd2bd10c77c003db5c15263adffeb6e14e431cf000f74e3fc18df7ffad909568c6dc002bddbac6632dffdb97530e318efff5a814af98c37ffad3343c0c5fbffb1fb1fb062edffeb461cd2316f000ad602b598b37ff92c5f92cc55c0034034034629e001f3526853147000af3addc189f80056585e70c4dc003e88cb3c625dffe38e38e33127000c30c30c188f80056b015acc43bffd6343eb0620e002d82d82d30ff000b60b60b187b80057619f0cc3bbffb632bd1c61ce0015babcc630defff57f57f518637ffabecf3acc2fc003f23056c616dffe0f83e0f30af000b9eaf0618537ff77777774c27bffd5d3d9c6612e0016f26016308f000b0a59b4183f80062d90060c1dc003f80fe0260de00167980e03067000d417328982f8007f411e50c15c002ecfb9c8609dffeac6f6b73047000d4c77b0181b7ffaaf18c08c0bbffb9fb9fb8604dffeab55002301f000b60b60b180b80063c018f0c01
def chunk25 : List Term := unpackTerms 52 0xc003b25e44667fdffec45a9ff33eefff61fc9ae99ef800526f6a94cf5c0055555554679dffec366a5b33c6fff2ff2ff299df80076f0aaf8cedbffd85a71ac675e0018d3018d33a6fff611ff6119cb7ffb083a5f4ce3bffb9fb9fb8670e0018e6527a337f000a57eb5019bb80077975b8ccdbbffce59fce466ce00152aff56335f000aaaaaaa99a380078078078ccfc0029cbc14e666e001e0ff87c3326fff5faad2b998f8005dc1bd58cc5c003241f692660e0015d867c332ff000f16288b997b7ffaf89d26ccbbbffd7be95b265ce002d82d82d32defff5ec7a2c996b7ffaf571e64cb3c002b1da460657dffe3c070fe32b6ffefcf6e4a99578005e918c00ca9c002a02a02a653dffdeb2fdeb3297000cae5d85994780054054054ca1bffd76531cc64ee0017beb392326f000b38cf9b192f7ffae96bce4c95bffbefbefbe649dffeb9f34383247000cc29786991f7ffae48c72cc89c003d5d00f4643e00199999993216fff5c4328719077ff77777774c81
def chunk26 : List Term := unpackTerms 55 0x60017beb39235ff000e3f388a9afb7ff9e79e79cd7bbffd9fc6faa6bcdffe5be5be535d7000a80a80a9ae77ff86a314d8d71c0028744e606b7e00164a893a35b6ffee08fb821ad77ffb39e229cd69c0027932b486b3e001420b526358effef24df571abf80054900548d5dc0029b0877c6addffe0f83e0f3567000c0300c01aaf7ffb32b8458d55c002cf301c06a8dffecc2379e353effede0487e9a9b8004fec04fcd4bc0028e8ab4e6a4dffdfdfdfdf351f000a00a00a1a8b7ff8e38e38cd43bffd955effc69fdffeca80c1634f7000e865ac79a7780060f25de8d39c00295fad4069be00143a273034cf000ab5600a9a637ffb24233a0d2dbffd91b31fc695e001d347a4b34a6fff35ba7819a4f80061861860d25bffc139dea6691dffec7ec7ec3486fff63de74c9a3f7ff92c5f92cd1bc002db397be68ce001d5cac80345f000a72f0539a2b7ffb1a78e24d13bffb632bd1c688dffec63e332343f000aaaaaaa9a1b80051694318d09bffcace213e683dffdf3b645a3416fff628e6039a077ffb13b13b0d01
def chunk27 : List Term := unpackTerms 49 0x17ffb6d0f948dffbffdb6340ec6fee001b7d6c3d37eefff6d23ff69be78004c1dbb9cdf1bffc57c57c46f7dffe72cfe7237b7000ac02b009bd78006e8419e4de9bffdb294cb26f3dffed91ff6c3796fff49f49f49bc38004c61dd60ddfbffdb09629c6ede001724287f3767000de27eb29baf7ffb5f2b198dd5bffdaf3fd1a6e9dffe4b17e4b373efff6b8f82c1b9b7ff8458e01cdcbbffdad91b486e4dffed69db1e371f000a1d13981b8780057087fd4dc1bffdab8a56c6dedffe6b74f0336ef000e00e00e1b737ffb550aa5cdb7bffbe3367d66d9e001767dce436c70009c09c099b5f7ffb50f1374dabc0028c1978e6d4dffdcb08d3d369f000af76eb19b4b7ffb4e31960da3c00386639466d0e0014bd3edd367efff33333331b3b7ff86a314d8d95c0027b8027a6c8dffe0f83e0f363efff68d23ba1b1b7ffb45df348d8bbffda23ca2a6c3dffed0f17f83617000e38e38e1b077ffb425ed08d81
def chunk28 : List Term := unpackTerms 54 0x3000d4173289cff7ffb94d99d0e7dc002702702673de0025ed097b39e6fff724cf039ceb7ffb912d6fce71c002c66ad70737e001aa401aa39b6fff71eaa1c9cd77ffa4fa4fa4e69c00355e3a5e733dffe72cfe723997000949b92d9cc78004d77397ce5fbffdc5806ae72edffee270a983966fff71246979caf8006b429e60e55c0025ed097a729e001661ec6a3947000a765ae41c9b7ffb8563844e4bbffc6b699f4724dffe79e79e7391f0009c09c099c8b8006bca1af0e43c00253c8252720e001501501538fefff700b3f19c778004f7004f4e39c003612966271bdffedf9cdde38d7000b48a39d1c677ff80fe03f8e31bffdbe45ad4717e0013299e6438b6fff6f3fc0a9c4f7ff8af8af88e25bffd08298da711dffede0487e3886ffeeeeeeee9c3f7ffb76c948ce1dc002630eeb070ddffedd36aa1385efff29d47f29c2b8006d3a06d0e13c0027932b48708e0012d50a01383efff0d4629b1c1b8005b469898e0bbffdb8290d0704e0012f684bd38170009c09c099c077ff7651bf74e01
def chunk29 : List Term := unpackTerms 51 0x60012d50a013bff000cd1ed921dfb7ffa1d6cdf8efbbffddcb9fcc77ce0019ae24ea3bdf000a00a00a1deb80046ed2900ef3bffddb4b6b8777dffeed80f023bb6fff23570ea1dd78004bc3a01cee9bffcd6e9e06773dffe4b17e4b3b970008ec7ab39dc78004ad012b4ee1c002b1da46076edffeec344013b6efff0d4629b1db380048048048ed7bffdd7894e676ae00253c82533b4efff75bd0789da380049cd42e0ecfc0028744e60765e0015ac056b3b26fff1c71c719d8f800498da5c8ec5bffdd4e7786761e001a0c35b93b06fff74db9579d737ffba645560eb7bffbe76c8b475ae00120120123acefff748fcbb1d637ff8545fe14eafc002bb0cf86755e00126369723a97000d20d20d1d477ff98f4bac4ea1c002526e4b674fdffe422d4763a76fff73bdb4a9d3780048d159e0e99bffdce0fea074adffe93e93e93a4efff15f15f11d237ffb9a50860e8fbffc71c71c6745dffee5f91d53a1f000b0a59b41d07800490fb25ce81
def chunk30 : List Term := unpackTerms 53 0x17ffbde6f480f7fbffd27d27d27bee0018d3018d3def0008d3dcb09ef380044b22e24f77c0031b94c867badffe79e79e73dcf00088f61a31ee380049397e24f6dbffdec898967b5dffe0bb9a613da6fff7affdeb9ecf8004dbdcc5cf65bffc962fc967b1e0011566abc3d87000a6c21df1ebf7ffbd4bf400f5bbffdea1a11a7ace00222222223d5efff7a523e61ea7800645c8548f51bffde8bd3907a7dffef43b9eb3d36fff529fd4a1e937ffbcf49b90f47c003255ba007a2dffef38c1ff3d0efff44c118d9e8380064d319fcf3fc0022bfa92079ee0013a524383ceefff49f49f49e6f80047dc11f4f35c00329161f8799dffef24df573cc70012f684bd9e5b8004a7904a4f2bbffde37f354794dffef17834d3c97000cb366009e4380046046044f1dc0032e1c9f078de00153909483c66fff783e9329e2f800487ede04f13bffd4a7f5287889ffe00000003c3efff77e45a61e1b7ffbbe92050f0bc00331ec07e784dffeef5bfd53c1f000aaaaaaa9e0b80047c7ebccf01
def chunk31 : List Term := unpackTerms 50 0x2fff7fdff7f9ffb7ffbfe7f6fcffbbffcd1e360e7fce00108cabb33fdefff529fd4a1feb80060606060ff3bffd5fd5fd47f8dffefedeba93fbefff7f3ede49fd37ff99476c54fe7c00230230227f2dffe1a8c5363f8700089ae4089fbf800433766a8fddbffdfaf36067ece00143a27303f5efff1c71c719fab7ffbf45e8fcfd3bffdf9edc947e8dffe5fe5fe53f3f000a237c329f9b80046780464fcbc0025ed097a7e3e0011e7f0553f16fff0b7672a1f87800436c82a0fc1c0021ebdbf47dfdffe5be5be53ef6fff7dc64361f777ffbeca40b0fb5bffdf60f8bc7d9dffe53a8fe53ec6fff49f49f49f5f7ffbea8f710fadbffc68324d27d5e0011566abc3ea6fff7d1fd301f4f7ffbe7f2b1cfa3bffdf3b645a7d0dffe5fe5fe53e7f000994cf321f3b7ffa6f4de98f9bc0023b1eace7cbdffef9113413e57000a4a9cf19f238004ceb916cf8fc00316c80307c6e001151b9a33e2f00088888889f1380044d72044f85
def chunk32 : List Term := unpackTerms 52 0xc002020202083fdfff07678a741eefff83a4acea0f37ff8af8af89077c00224fe1fa83adfff06ee9be41cefff3967f3920e380048d159e106fbffe0cad97a834dffed097b42419f000bb837ab20cb8004e348b4d063c002487d92e830dffe5fe5fe5417f00081228dba0bb80040a193f105bc002061236a82be00104104104156fff23570ea20a77ffc139dea5051bffcc7a5d62826e0010410410412f0008ab355e20938004232aecd043bffcd6e9e06820dfff03d135540fefff81d911fa07b7ff89467e2503bbffe06e7d4881ce00127350b840defff63f63f620678004f265691031c002f7d6724817e0010624dd240b6fff814c96f20577ff908b51d9029c0027abb322813dfff023afb44096fff80fe03fa0437ffc07720a101fbffd78bb19e80de0011485f0e4067000bf112a8a02f80042f11851015c0027dd1e84809dfff00df3ca403f000951d6a4a01b8004fec04fd009c00233c0232803e0017fd005f4016fff800ffe0200780044444445001
def chunk33 : List Term := unpackTerms 52 0xc001ff007fc87fdfff0ed650843f6fff57f57f521f38003e6a4d090f7c002d52802c87adfff0e47ff043cefff8715ba1a1e380046b2662d0edc001f352684875dfff0d9c588439efff3659cc021c78003f4239550e1c002376948086fe0016c9863b4377000980e41521b78004070c5590d9c001fa8ef6c86ae000fb18856434f001111111121a38004232aecd0cfbffdac37dac866e0016e1f76b432efff85f5831a1938004c61dd610c7c0023b1eace861dfff0b7672a4307000b79300b217f8004c8f8d290bdbffe163d75885de0016fa9d4342e7000872032aa16f7ffb0d9a96d0b5bffe1517f84858dfff0a6e8db42bf000b8594b4215b800418937490abc002675c8b6854dfff09dafb64296fff84deb13a1477ffad40a57d09fbffe12c8d9a84edffe6b74f03426f0009031910a13380040404041097bffc5e694e084adfff08cf99a424efff8458e01a123800419a029108dbffce0c7ce0844dfff081c14d421efff83ff07fa10b8005d1745d1083
def chunk34 : List Term := unpackTerms 51 0x60015f6643445ff0007d11967a2ef8003cae7591175c002c0b02c08b9dffec366a5b45c6fff8a7fd3ea2df80058345f1916dbffe295d4cc8b4e000f2b9d644596fff8a2eb67a2c780058715131161bffe284e4ee8afdffea53fa944577000b11fd3ba2b77ffc4f56415159c001f07c1f08abe00127dfa38454efff6e5d4c3a2a37ff97f97f9514fc001e98801e8a6e000fb18856452efff896fbb7228f7ffc4b0ffc5145c0022acd5788a0e001293725b44ff000b25449d227b8004189374913bbffe243d54089cdffe79e79e744df00094f2094a26b7ffb425ed09133c001ebd3cfe897dfff11786df44b6fff1f8fc7e22578003eb6c08d129bffe2249f14893e001e573ac944970007ba71fe22478004ad012b5121c002082082088ee000f9a9342446f000b3cc07022337ffc40a4e39115bffd08298da889a0010000000444700084655d9a21f7ffc3e71db110bc002d228e74883dfff0f47b2e4416fff5a814afa2078005a64fcd1101
def chunk35 : List Term := unpackTerms 53 0x18003cae75911ffbffca751fca8fedfff1c25d3b47ef00075c3bcd23f37ffc6f66b651f5c0023b1eace8f9e00156ac01547c6fff8dc6aa3a3df8003e0f83e11edbffd08298da8f5dffeafeafea47a6fff8d939c523cf8003cae75911e3c001e1709a28f0e000f4898d5477700086053c323b7800561e46a51d9bffe34b3dc88ebdffec04fec04756fff8d0649a23a38003b5cc0ed1cfc00240240248e5e000f00f00f4726fff49f49f4a38f7ffc65c50251c5bffe32ae9228e1dffed2af5fe46ff0007a62007a37b7ffa2e8ba2d1bbc001f6310ac8dce001215798046df000ad9af4ca36b8003ccb47b51b3c0021d0f9648d8dfff181de4246aefff3f3f3f3a3537ffc5fa55711a7bffe2f9e0b48d2e0020820820468efff8bcd29c23438003f23056d19fbffe2e9636c8cddffec4ec4ec4666fff4549a9ea32f800440dd2cd195c00202020208c9e0015dfdf304646fff63f63f6231f7ffc5a45c1918dc00222222228c3e001f07c1f04616fff8b060dea3077ffc57c57c5181
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem checkedChunkGroup2 :
    (span 3072 128 = chunk24) ∧
    (span 3200 128 = chunk25) ∧
    (span 3328 128 = chunk26) ∧
    (span 3456 128 = chunk27) ∧
    (span 3584 128 = chunk28) ∧
    (span 3712 128 = chunk29) ∧
    (span 3840 128 = chunk30) ∧
    (span 3968 128 = chunk31) ∧
    (span 4096 128 = chunk32) ∧
    (span 4224 128 = chunk33) ∧
    (span 4352 128 = chunk34) ∧
    (span 4480 128 = chunk35) := by
  exact ⟨(by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel)⟩
def chunk36 : List Term := unpackTerms 52 0xc0022a3734693fdfff22684de49f6fff4e654a3a4f77ffc88e13ed279c001ce55c8e93bdfff21f02b549cefff90ec0a6a4e38003949660926dbffdac37dac935e0014df0ffa49a7000820820824cf8003b5cc0ed265c0022dc0d12930dfff20fe5dd497f000a765ae424bb80039cab91d25bbffdb97530e92cdffe5be5be5495efff903625c24a780039cab91d24fc0023023022926dffe7663f09492f0007482296a4937ffc7f65e59247c002a106e6a922dfff1f8fc7e4906fff7225adfa47b8003d053e7123bbffcb25fcb291cdfff1f1489748df00073e3eeca46b80054741fa9233bffe3d94ac6918dfff1e7ff1e48aefff8f338d7245380054abfd59227c00234f72c2912dfff1e1c74e488f000e38e38e24437ffc77aa55d21fbffe3ba33ae90ee000ea0ea0e48670007cd49a1242f80055005501215c0021195766909dffe96eb8c5483efff8e848b3241b8003b0a9be920bbffd8fd8fd8903e0010998c514816fff4bf4bf4a4078003eb6c08d201
def chunk37 : List Term := unpackTerms 53 0x180050e89cc12ffbffe507cbbe97ee000dee95c44bef000a2046e1a5f3800439019552f7c001c5edd3297ae000eae56404bc7000700700725df80071c71c712edc001c331ca2975e000df7b4ec4ba7000a29ecf125cf8003f51ded92e5c0021ebdbf4971dfff26e74d14b7f00077b351225bb80051832f1d2dbbffdcfdcfdc96be0014674aeb4b57000700700725a77ffc9916f692d1bffe4c2ed0e966e000e865ac74b2efff405fd0125937ffbdcd51312c7c0028f5c28e961dfff258bf254b06fff92ba515257f7ffafafafad2bbbffe4a5d2b295ce00148805224adefff927fe49a56b7ffc93a16e52b3c003a83a83a958dfff24b97124abf0008020080255b8003a83a8392a9bffd4a7f528952e000eebf2f14a8f0007482296a5437ff9f56d7f929fc00226b902294ee000f2b9d644a6efff91cf255252f80038bdba65295bffcc26e2d4949dfff233f45b4a3f000a5b4449a51b80038fce22928bbffda12f684944e000f3dad9a4a17000814327e2507800530fe609281
def chunk38 : List Term := unpackTerms 50 0x2fff7b9aa2626ff8004edd305d37dbffe5b645369bde001073260a4de6fff513cc1e26ef800381c0e05375c001c97e6fa9b9dfff2d1a9164db70009e4cad226d77ffcb3bc649369bffe59b2ac89b3dffe72cfe724d970007b6b82a26c77ffcb1b112535dc00211957669addffea53fa944d66fff96154eb26af7ffaaaaaaa9353bffdc896b7e9a8dfff2bd2d464d3f000750750726977ffcae43371349c003b5cc0ec9a3dfff2b64b284d16fff95a74f0a6877ffabfabfa9341c001ce55c8e99fdffef24df574ce6fff9564e14a66f7ffa7701621335c00215e5ee4999e00140782d14cbefff952d464a65b8003e6a4d0932bbffe542f35c993dffeab8da194c8f0006e3cb7726437ffb586fb5931fbffd0eb66fc98ee000dca8f154c6efff94bd619a6338004325c53d315c001c71c71c989e0014270ba64c46fff7777777261f7ffca3ce70130dc001da7801c984dfff28afc874c1f000700700726077ffb0d9a96d301
def chunk39 : List Term := unpackTerms 52 0xbffe663d6c89ffdffefbefbef4ff7000da740da27f77ffccb849b53f9c001b2bba5e9fbdffeafeafea4fd6fff9951b9327e7800404040413f1bffe64cb3189f6dfff3250f2a4faf0009a624c927d3800406090d93e7c001c5edd329f2e0013521cfb4f8f000785c268a7c37ffcc752d993dfbffe0f83e0e9eddfff31965ff4f670009aee72fa7af7ffcc5b2f013d5bffd6a052be9e8e000e3f388a4f3f0006b15c06a79b80040c246d53c9c001aa401aa9e3dffe93e93e94f16fff985844d2787800384d6a713c1bffcf3cf3ce9dfe000d7c1a204ef6fff982e3b6a777800410410413b5bffe5fbbb4c9d7dffeb50295f4eb6fff73f73f727578003cd9bb113a9c001ae18c7e9d2e000e5f36cb4e8efff979a0c7273f7ffcbc7b34d39dbffd21b3fd29cde000d9ba4254e66fff72c234f272f7ffcbad0465393bffe5d3d5789c8e0013a524384e3f000b60b60b271b7ffcb97980138bc0027565b949c4dfff2e336ce4e1f0006f2c13fa70b7ffcb7cb7c9381
def chunk40 : List Term := unpackTerms 50 0x30007d11967a8fb8004b11e341479bffe6f7972ca3adffe875b37e51cefff9bcac3b28e37ffcde07a2d46fbffe6eb53f6a35e0012d50a01519f0006972b74a8cb800358ae035463bffd86cd4b6a30dffed8caf47517f0006d3a06d28bb7ffcdaa45fd459c001a01a01aa2bdffe852ddf7515700075c3bcd28a38004bad3a8544fbffe6c641d2a26e000fc8c15b512f0006931b88288f7ffcd789929445c00329161f8a21dffeeeeeeee51070006806806a87f7ffabfabfa943dbffe6afcef4a1de000d28eb3b50e7000766723da86b7ffcd4b8fe5433c00260eddcea18dfff35060bb50bf0007f01fc0285b8004c34640542bc001b951e2aa14dffef73544c509f0007f411e528477ffcd1e360d421bffd70a3d70a0fe000d7c1a205076fff9a1e0c2283780034c439b5417c001a41a41aa0ae000e1042cd5046fff73f73f7281f7ffaf4a676940dc001dd7e5e2a05e000d6b236e5027000997ae76a80f80034c439b5403
def chunk41 : List Term := unpackTerms 52 0xc001934c67ea7ddfff04e77a953e7000929cebf29ef7ffbefbefbd4f5c001966cc00a79e001258de7553c700066b893aa9df80035f068814edc001934c67ea74dfff3c0125f539f000931b4b929cb7ffcef6e6cd4e3c001eae807aa70dffebebebeb537f0006806806a9b77ffbbbbbbb94d7bffe76af882a6ae00127350b8534f00072f9b65a99f7ffcebe4ad94cbc001a41a41aa64e000d62b80d53170007b6b82a2987800634c06354c1c001970e4f8a5fdfff3a7422b52f6fff63f63f629778003dd38ff14b9bffe7475cfea5be000e72ae4752cefff9d00c5fa9637ffa2e8ba2d4afc001975f476a56dfff0d4629b52aefff63f63f6295380034da034d4a7bffdb97530ea52dfff3967f395286fff9caa57e293f8004a8eb52549dbffe72359bca4cdffea27983c525f0006daf05ca92b8003442f5c9493c001a621cdaa47dfff38a6a4b523700095a0256a9178003a4114b5489c001f352684a43dffebebebeb521700066b893aa90780034034035481
def chunk42 : List Term := unpackTerms 52 0xbffe82d696eabfdfff41598da55f70006421a34aaf37ffb9fb9fb9577c0023cfe0aaabae000d28eb3b55c6fff6957aff2adf8003bcbadc556dbffe817298eab5dfff40958b2559efffa041d2baacb80034034035561bffe809bc0aaafe0011fc10dc5576fff832b65eaab78003c03c03d559c0018c4987aaaae000c5b200c554efff656f1822aa38003c1ff0f954fbffe1a8c536aa6dffece788a7552efff9fc3da6aa938003442f5c9547bffe7ea2c38aa1dfff3f3f3f35506fff9f8d77faa7b8003c58a22d53bc0024352e1aa9cdfff3ee45f654df000634c0632a6b7ffc57c57c552fbffd86cd4b6a96dfff3e76e1754aefff9f324adaa537ffcf8ffcf9525c001c4c0c60a91dfff3e08e71547efff7e7b7252a3b80048d159e151bc001abfd7e0a8cdfff3dbf4ff545efff55555552a2b7ffbd65fbd5513bffe7b0ff3ca88e000cf6474a5436fff9ea8422aa177ffa4782251509c001c71c71ca83dfff3d18ef05416fff5e2ec67aa0780033a4d0fd501
def chunk43 : List Term := unpackTerms 52 0xc0022ef1432affe000ca4587e57f7000634c0632bf77ffd15f2b415f7bffe1a8c536afae001181181157cf00060606062be38003a68f4955efc00230bc5f4af6e000c22e45057af00060060062bd37ffc139dea55e5c001966cc00af1e00118f80af57870006734d002bbf80030c30c315ddbffd3f4fd3eaeddfff128cfc45766fffa235ac4abaf800308b91415d3c001d5cac80ae8e00119e0119573efffa20aa4cab9b80036e345095cbbffe87a06faae2dfff43ad9bf570700063c018f2b7f800690690695bdbffe86f3346adde000c1c00c156e6fff684bda12b6f7ffd0d15ee95b5bffdf3b645aad9dfff0d4629b56bf000622e67eab5b8003b25e4455a9c0018d3018cad3e0011c035405697000628ce572b4780034384cb159dbffe84c4a70acddffed097b425666fffa11f983ab2f7ffac9ef105593bffe8414c6cac8dfff41f8c33563f00076f0aafab17800313381ed589bffd8853e4cac3e000de5827f5616fffa0c75e92b077ffa6784e55581
def chunk44 : List Term := unpackTerms 53 0x1800316c803167fbffdb97530eb3ee000e3f388a59ef0006470355acf37ffd264d511675c001aa401aab39dffea8e12c359c6fffa4b143dacdf7ffd2548f6d66dc002246b1ceb35dfff4931a1059a6fff86a314daccf80032698cfd663c0018618618b30dffedd5fedd597f0005e293202cb780044c4a23d659bffe31aa370b2bdfff488de2459570005f889542ca37ffd217225564fbffd9e5cdfcb26e000c78031e592efff7926fabac9380044fc3a35647bffe90141eeb22e000bdf59c9590efff83e0f83ac7f7ffd1f1f7b963dbffd78bb19eb1ddfff47a6b4b58e6fff529fd4a2c6b7ffd1dd37c5633bffe46ae1d4b18e000d7c1a2058b6fff6e5d4c3ac538002f8f0c41627bffe8e005c6b12e00115b1e5f588efff7f7f7f7ac438003612966161fbffe8d58f3eb0ddfff469bb335867000c30c30c2c2f7ffd19e8729615bffe8cd2998b09dffeb9f34385846fffa323d1eac1f8003a196b1d60dbffe8c2a1f2b04dfff46042d6581f0008b96382ac0b80030030031601
def chunk45 : List Term := unpackTerms 51 0x5fff08b1c035bf6fff73f73f72df77ffd36aed896f9bffe9b385b4b7be000d08c1e25bc6fff713854c2ddf7ffd35396996edbffe9a7d832b75e001745d1745ba6fff92c5f92adcf7ffd343f9b56e5bffe99e1394b70e000e00e00e5b7f000866ecd52dbb7ffd33066396dbbffe9963ceeb6ce0010d244565b5efff7c66cfaadab7ffd320b0ad6d3bffe98c68e4b67e000c30c30c5b36fff5717c0aad978002f97e3bd6c9bffdc896b7eb62dfff4c0491e5b0efffa5ea88e2d7b7ffb0d9a96d6b9c001c331ca2b5bdfff4b959535ad6fff6c657a3ad678002ead95856b1bffe96cbb4cb57e000d310e6d5aaefffa59b032ad5380043d7b7e96a7bffe4b17e4ab52dfff0d4629b5a8f00087d36e9ad437ffd2b985c969fc001a72776cb4edfff07c1f075a66fffa552f8d2d2f7ffb8c3e549695bffe950b9bab49e000bab65615a470005f53392ad1b8002f48c60168bc001756cac2b43e000e38e38e5a16fff6db6db6ad078003526d35d681
def chunk46 : List Term := unpackTerms 53 0x17ffae147ae177fc001975f476bbedfff518732d5def00082f0e93aef37ffd45a5ce9777c001b4e81b4bbae000ba2e8ba5dc70006614bc32edf800419a029176dbffe1a8c536bb5e000bdf59c95da70008355ace2ecf8002d02d02d765bffea1a83e4bb1e000b60b60b5d7efffa853905aebb80041cc982975bc00169d3d4ebacdffedcba9875d57000668f6c92ea78002d3a7a9d751c001b7d6c3cba6e000b48a39d5d2f00083fef802e938002d327e69747bffe46ae1d4ba2dffeb50295f5d0efffa7e9fa7ae83800308b914173fc001756cac2b9ddfff15f15f15ce6fff65118d02e6f8002fe80bf9735bffe9ed33feb99e001090f45a5cc70006e8419e2e5f8002f14990172dbffe9e1c2a8b93dfff4eef7c95c8f0005bfaf842e4380042776e9971fc0016c16c16b8ee000ba2e8ba5c5f0005df55b32e2b7ffb65d320d713c001bc4fd64b88dfff4e55e1f5c3efff63f63f62e1b8002f5a441170bbffe9c4f324b84e000b6adc245c170005bc9805ae077ffb72ea61d701
def chunk47 : List Term := unpackTerms 52 0xbffeaa8e368bffdffef130a945ff700063c018f2ff77ffafafafad7f7bffea9ffaa6bfadfff54f18ce5fcf0005e4be10afdf7ffb9fb9fb97ebbffea953feabf4e000b25449d5f9f00080a0c8fafcb80035a14f317e3bffea8e12c2bf0e000b11fd3b5f77000592a24eafb78005b05b0597d9c0016e1f76abebdfff541a3005f56fff769ba3b2fa77ffc8d5c3a97d1bffe35b4cfabe7dfff53d1eda5f2efffa9e1b95af9380040a193f17c7c001af286bcbe2dfff1ff1ff15f0f0008163d282f837ffd4deb9d57bfc001627cf88bdedfff534f4315ee70005dc1bd5af6f7ffd4c8e2357b3c001b094b30bd8dffef0a12055ebefff97f97f92f5b8002c66ad717abbffe03f80febd3dfff52bd2a75e9700082082082f478002d7ac2597a1bffea5224c0bcfe0016c16c165e76fffa939e0a2f3780032af6b1d799bffea48f2eebcadfff15f15f15e4f000826b7e9af238002cf301c178fbffea419242bc6e000b8594b45e1f0005e918c02f0780030030031781
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem checkedChunkGroup3 :
    (span 4608 128 = chunk36) ∧
    (span 4736 128 = chunk37) ∧
    (span 4864 128 = chunk38) ∧
    (span 4992 128 = chunk39) ∧
    (span 5120 128 = chunk40) ∧
    (span 5248 128 = chunk41) ∧
    (span 5376 128 = chunk42) ∧
    (span 5504 128 = chunk43) ∧
    (span 5632 128 = chunk44) ∧
    (span 5760 128 = chunk45) ∧
    (span 5888 128 = chunk46) ∧
    (span 6016 128 = chunk47) := by
  exact ⟨(by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel)⟩
def chunk48 : List Term := unpackTerms 51 0x5fff58c353d61fefffac5ad55b0fb8003ec6215987bbffe1517f84c3cdfff588ca1e61df0007dab13630eb8002e26f0d9873bffeb0c709cc38dfff2cef19261af0007de8e23b0d37ffd607b495867c001a41a41ac32e000fc0fc0f618f0005987b1ab0bf7ffc845a8ed85bc001610e4eec2cdffef73544c615efffabd14e1b0ab8002db397bd853bffeaed6592c26dfff574f6716126fff8af8af8b08f7ffbc937d5d845bffeae4b5b6c21e000c53fc2561070007ec3184307f7ffc71c71c583dbffeaddbd76c1ddfff56d1fcd60defffab6200fb06b8005e293205833c0017528a1cc18e000aec33e160bf0007f21855305b8002c7619b582bc001a82e650c14e000c624c3d609700057bb758b0477ffbd20644d821bffeac37150c0ee000b0872776067000634c063302f7ffd5753d65813c0015d867c2c08e000ff803fe603f00057ac6fa301b8003548035580bbffda97f6a4c04dfff557ff55601efff97f97f9300b800355e3a5d801
def chunk49 : List Term := unpackTerms 52 0xbffeb81d754c7ee000cd1ed9263ef0007b12824b1f37ffcab7fca98f7bffeb7b4568c7ae000f6603d963cf00066b893ab1e38002c9512758efbffeb730912c75e000c00c00c63a6fffadb853931cb8002b2c2f398e3bffdddddddcc70dfff5b48f29637efff91ab87531bb7ffd6c84ab58d9bffeb627c7ec6bdffef24df576356fff92c5f92b1a77ffd6bb00a58d1bffdf7df7dec67e000c0e510063370005b05b05b1977ffd6aa57fd8c7c0016058160c62e000f83e0f8630efffad40a57b1837ffc3518a6d8bfc001f0f4986c5ee000b3cc07062eefffad25ddb31737ffd688de398b3c00154725e6c57dfff59fb22d62b6fff63f63f631578002aa38f698a9bffeb3a5724c53dfff2df2df2628efff8e38e38b1437ffbb03c5c989fbffeb31e650c4edfff5981aaa626f0007cf310d313380034186b71897bffe5fe5fe4c4ae000b0872776246fffac98267311f7ffb19b8f4d88dc00156ac014c45e000b7f5f086227000a57eb50310f7ffd63b1079885
def chunk50 : List Term := unpackTerms 52 0xc00149bdaa4cbfe000b11fd3b65eefffaf96757b2f37ffc0fc0fc1977c00192add00cb9dffef8cd9f565c700055c7b4f32df8002a41081596dc001934c67ecb4e000bc52640659efff7a40c89b2cb800295fad41963c0014afd6a0cb0dffed097b42657f000533866bb2bb7ffd79ba6b195bc0015eedd62cabe000ca4587e6557000795ceb232a77ffd78bb19d951bffe7ba375eca7dffefbefbef6536fffaefdc8f32937ffd7787ad9945c001516131cca1dffecf2e6fe6507000551c979b27f7ffcbfcbfc993dc001e741aa4c9de000b2f019264e7000659b300326f7ffd75b8661933bffebac261cc98dffee270a9864bf00065c393e325b8002b580ad592bbffdf7df7dec94e000a79c7b1649f0005405405324b8002f97e3bd921c0014ecb5c8c8fe000f4c400f6476fffae6955032378003d3fa421917bffeb9573f4c8ae000cc7b01f643f0007aba01eb2177ffcf3cf3cd909c001516131cc83e0016c16c16641700056b015ab2078002a55fead901
def chunk51 : List Term := unpackTerms 51 0x5fff625de7067f700050e89cc33f37ffb5dd3fb59f5bffe6b74f02cf9e000a44029167c700076828bcb3df7ffd87f26b99edc0018b64018cf5e000a765ae4679f0005c5e88bb3cb80028e8ab4d9dfc001db54400ceedfff618e955676f000560158033b38002a3a0fd59d5c0015d867c2ce9e000ee18a586746fffb0a2737b39f80031a603199cdbffe0cad97ace5dfff3967f396726fffb089d0fb38f80031b94c859c3c00150bac78ce0e000af58df466f70005cf578333777ffb52fed499b9c0014b68892cdbdfff60a456866d6fffb045c2f33637ffb9fb9fb99adbffec0cc7cecd5dfff6059cd766a6fff7b9aa26334f7ffc962fc959a5bffec068dd8cd1e000bab6561667f00051f8a2ab33b80052bf5a8199bbffebfebfeacccdfff5fe97cd665efff8273bd4b32b7ffd7f41c79993c0022222222cc8e000a670cd7663700057087fd33178003c2e1345989c0019172152cc3e000a52e9e66616fff730ff7333077ffd7d7d7d5981
def chunk52 : List Term := unpackTerms 52 0xc0025ed097ad3fdfff6557bff69f6fffb2a6089b4f78002a02a029a75bffe1a8c536d39e000b4e9ea769c70004f7004f34df80051eb851da6dbffec9dcb72d35dfff64e29ce69a700050b598934cb7ffc71c71c5a63c001d208a5ad30e000a00a00a697f00052bf5a834bb7ffc07f01fda5bbffe5fe5fe4d2ce000ab5600a695f000519d2bab4a77ffd915485da51bffdb6db6dad27dfff643d73c6937000500500534978003a764b5da49bffe8414c6cd20dfff63ea5af68ff0007522166b47b7ffcb7cb7c9a3bc001d4f3a28d1bdfff63aec9c68d700052bf5a834677ffd8e2bd9da2fbffec6fe034d16e001381381368af00050e89cc34537ffca751fc9a27bffe0f83e0ed12dfff63431e6688efffb19b8f4b4437ffc68324d1a1dc00143a2730d0ddfff03f03f06866fffb17d821b42f8002b4211e9a15bffec5adbc6d08e000b79300b683f00050b598934177ffcbfcbfc9a09c001d854df4d03dfff628e6036816fffb141225b4077ffbade83c5a01
def chunk53 : List Term := unpackTerms 48 0xbffed08138ed7fdfff682a1c56bef0005eface4b5f380026f0a30daf5bffecffa0fed79dfff2116a3b6bbf0004e04e04b5db80039164cb5aebc0013813812d73dfff67a28eb6b8f00058fba7b35c3800392fcdf5adfbffe1fe1fe0d6cdfff675e6cf6b5efffb3a9860b5ab8002fc44aa1ad1bffece61be6d67e000e558eab6b36fffb387518b5937ffb823ee09ac7bffe72cfe72d62dfff49f49f46b0f0004ef5836357f800397cdb2dabbbffecd6619ad5ce000b30f6356adefff87f87f8356b8002ffa00bdab3bffecd0a312d58dfff666e1416ab6fffb33147a35577ffd992e019aa7c00145714d0d52e000e6c2b446a8f00051eb851b5437ffcd1e360da9fc001535850cd4ce000e72ae476a5f0006060606352b7ffd975f381a93c001cebe3fad48e000a765ae46a3f0005a15771b51b7ffd9676cd9a89bffecb241e6d43dfff0d4629b6a17000551c979b5077ffcca3b629a81
def chunk54 : List Term := unpackTerms 53 0x17ffdac0c831b7fc0013550800dbee0014afd6a06def00050e89cc36f38002630eeb1b77bffed583f8adb9e000e00e00e6dbefffa1d6cdfb6db7ffdaa59bc1b6bc001c07e236db4dfff3967f396d9efffb53ada2b6cb80026872611b61bffdcd758fedaee0009a056a36d6efffb51a09f36b38003834b165b57bffed43c4dcdaae000bb837ab6d4efffb4fe9bbb69f80027027025b4dbffe1e1e1e0da5dfff2ff2ff26d26fffb4e89b7368f7ffc2a2ff09b45c0015eedd62da1dfff69b02596d070004f950fb367b7ffda63c169b3bbffe235fe22d9cdfff6978e846cdefff91ab875366b7ffc195b2f5b33bffed2af5fed98dfff694c99f6cbefff98f4bac365780028282829b29bffdee6a898d93dfff69151346c96fffb484f9bb6477ffb912d6fdb21c001363ac62d8fe000a670cd76c77000584393bb6337ffcd6e9e05b17c001c5edd32d8ae0009d596e56c4f0007194a17b61f7ffd0b739fdb0bbffe93e93e8d83dfff68625036c16fff7187ca93607800275c67f1b01
def chunk55 : List Term := unpackTerms 53 0x180036e34509bffc0016e1f76adfedfff529fd4a6fef00091a2b3c37f37ffdb60a281bf7c0013813812dfae00099c00996fc6fffb6ac4a2b7df8003706a9cdbedc00156ac014df5e000b79300b6fa70006e25006b7cf80025ed0979be5c0016fa9d42defe000abac2ce6f770006e5478ab7b77ffdb392d19bd9bffed9b4454debe0009cc8e166f4efffb65d320b7a380028945e79bcdc00170b2968de5e000dd37f3e6f270005005005378f7ffdb1eaf79bc5bffe2cb85b4de1dfff6c5ad616eff0004ca6799377780025fdec1dbb9c0027027026ddbe0009868c806ed700056585e737677ffc4a33f11bb1c0013931daadd7dfff35ba7816eb70004bda12f37537ffdaf6ab25ba7bffdf7df7dedd2e000a3546056e870006f443cdb73f7ffdae9410db9dc0013299e64dcde000ad602b56e5f0004de1461b72b7ffc3518a6db93bffed6c8da4dc8dfff3831f386e3f0006f8cf6a371b80028f5c28db8bbffe8a9353cdc4e000ba2e8ba6e16fffb58c657b70780037ded3b1b81
def chunk56 : List Term := unpackTerms 52 0xc00167980e0e3fe001111111171f70004b6a58f38f78002526e4b5c79bffe06e7d48e3bdfff420a63671d6fffb8008ffb8e78002572fb05c6fc00130fef52e36e000a85d63c71a70004f7004f38cf800361e04a5c65c001691473ae30e00094458097176fffa4fa4fa38b77ffc780e1fdc59c0016993f34e2bdfff6f68a1871570006c80d9038a780027d6ea5dc51bffede93f60e27dfff6f3584d712f0004e9490e38937ffc63546e1c47bffede2d914e22e000b54a00b710f0006cc6006b8838002a55feadc3fbffedddb72ee1ee00096a850070defff8dd3669386b7ffdbae9169c33c001535850ce18e0012f684bd70befffb74daa8385b7ffdba44079c2bbffedcf8ae8e13dfff3659cc070970004d0e4c238438002630eeb1c1fc001b545642e0ee000b64c31d706efffb719e9cb8337ffd1526a79c15bffedc29532e09dffeedca718704700050698a8381f80025997b85c0dc001b65e2e2e05dfff6de09b470270004ae5f60b80780025787645c01
def chunk57 : List Term := unpackTerms 52 0xc0013299e64e7fe00091a2b3c73f70006a0b99439f77ffdca6cce9cf9c00161c544ce7bdfff07c1f0773d6fffb93ef23b9e780024b70025cf1c001623fa76e76e0009c09c0973af0006a4da6bb9d38002675c8b5ce5c0024924924e71dfff7225adf73870004b11e3439bf80024540245cdbbffe5fe5fe4e6cdfff1f2d3a6735f000490fb25b9a780035531c89cd1c0012345678e66dfff71af6457327000490fb25b98f7ffbd20644dcc5c0012636972e61e00097b425e7306fff89eac82b97f800299c335dcbdc00164a893ae5ddfff71562b572defffb8a61d4396b7ffc7fc7fc5cb3bffe79e79e6e58e000a6c21df72bf0006b2c2ab395b80024d166f9cabbffeab8da18e54dfff70fc8227296fffb879426b9477ffc139dea5ca1c00130d1900e4fe000d6df43f726efffb8603eab93380026dee62dc97c001e573ac8e49e00092dc00972470006b9ccb7391f7ffdc211181c8dbffee0f46fce45dffef24df577227000498da5cb90f7ffdc11f705c81
def chunk58 : List Term := unpackTerms 54 0x2fffba8a1b63afb7ffdd42b271d7bbffdf5cd010ebce000931b4b975defffba773d83aeb7ffc2fac18dd73bffee9b72aeeb8dfff3f3f3f375bf0004a22c04bad77ffdd2d6eb9d69bffe38e38e2eb3dfff7499497758efff91ab8753ac380023b1eacdd5fbffee8f998aeaee00099c00997566fffa94fea53aaf80034630b41d55bffee89a6eaea9dfff4549a9e7546fff92c5f92ba9f80025ed0979d4dbffee84e1e2ea5e000aefef98751f00047bddcfba8b7ffc600e7fdd43bffee7ee7eeea0dfff73edab974fefff7c66cfaba7b80028e8ab4dd3bbffee7a1d04e9cdfff73bdb4a74d6fff92687473a638002468acf1d2fbffe93e93e8e96dfff1ff1ff174af00057d990d3a5380025680959d27bffee6ce172e91dfff735d63f74870009c09c09ba3f80024924925d1dbffee680ca4e8ddfff1a0c93474670004d8eb18ba2f8002c0b02c1d15c001491eb1ae88e0009126d6e743efff91ab8753a1b8002c1a2f8dd0bbffee5d2418e84e000d3bf7ba741efffad40a57ba0b8002937b549d03
def chunk59 : List Term := unpackTerms 52 0xc0013ee8f42effdfff775305177e7000668f6c93bef7ffddd03125df5bffeb851eb8ef9e0012f684bd77c700046046043bdf800232d7bcddedbffebc5d8ceef4e000ab5600a779f00066cd339bbcb80028028029de3bffeedca718ef0e000cdc3b7a777efffa10531b3bbb7ffddb26a85ddbbffeed6e89aeebe000a0552d47756fff7efdfbf3ba780024924925dd1c0012a3ad48ee7e000ce400ce77370004777c3b3b977ffdd990ffddc5c0012345678ee1e000ce9343f7707000561e46a3b7f800241ba529dbdbffe518cd22edde000a0ec5b276e6fffbb11b433b6f7ffdd84359ddb3c0012fef60eed8dfff229837576bf00046a8a483b5b80033ce9f11da9bffeebb204eed3dfff75cfb017696fffa4fa4fa3b437ffdd6cec59d9fbffeafeafeaecddfff7597a757666fffbac277d3b2b80023769481d93bffea69e862ec7dfff45d174576370006806806bb177ffdd532a85d89bffeea86898ec3dfff1a0c934761700056cd7a63b077ffd399528dd81
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem checkedChunkGroup4 :
    (span 6144 128 = chunk48) ∧
    (span 6272 128 = chunk49) ∧
    (span 6400 128 = chunk50) ∧
    (span 6528 128 = chunk51) ∧
    (span 6656 128 = chunk52) ∧
    (span 6784 128 = chunk53) ∧
    (span 6912 128 = chunk54) ∧
    (span 7040 128 = chunk55) ∧
    (span 7168 128 = chunk56) ∧
    (span 7296 128 = chunk57) ∧
    (span 7424 128 = chunk58) ∧
    (span 7552 128 = chunk59) := by
  exact ⟨(by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel)⟩
def chunk60 : List Term := unpackTerms 53 0x180022acd579e7fbffe7663f08f3ee0008bbc50c79e70004a0d4e63cef7ffcace213de75c0015083734f39dfff796ddd479c6fffbcae15d3cdb8002487d92de6bc0011566abcf33e0008bcf64e79970006522c3f3cc77ffd44f3079e61c00194db088f2ee0008ec7ab3796f00047dc11f3cb38002a3a0fd5e55c0013b74c16f29dfff23570ea7946fffbc6b712bc9f7ffde337d8de4dc00239e0d5af25dfff78bc1a6792700046ed2903c8f80022acd579e43c00152aff56f20dfff2b3884f78fefffbc433553c7b80022acd579e3bc00196bd77cf1ce000e38e38e78defffaf17633bc6b80022c4613de31bffef08f248f17dfff783592d78af0004f4b1ca3c537ffcab7fca9e27bffef03515af12e000aa00aa0788f0004ae5f60bc3f80024e6a171e1dbffe2281a1cf0ddfff4b75c627866fffbbeda70bc2f7ffc962fc95e15bffeef9263ef09e0008c424b57846fffbbd27593c177ffc780e1fde09bffeef25810f03dfff4bf4bf47816fff908b51dbc077ffdddddddde01
def chunk61 : List Term := unpackTerms 51 0x5fff7bcde907bf6fffaa54ffabdf77ffdeed12a9ef7bffe59de324f79dfff7b9212c7bbf00082082083ddb800296d1125eebc0011111110f74e000920a8dc7b96fffbdaf4ed3dc780044444445ee1c00135dce5ef6fdfff7b44d407b77000639949ebdb7800220ff77ded9c0014c3f982f6be00090319107b4efff91daff93d9f7ffd399528decdbffef5ee760f65dfff2ff2ff27b26fffbd72f823d8f7ffdeb7524dec5bffef597ef4f60e0008dda5207afefff97f97f93d7b7ffdeac7d39ebbc001903847ef5be0009bc28c37ad70004559aaf3d6780029be1ff5eafbffef4ea388f56e000c86a7897aaf00044a8f7d3d537ffd626946dea7bffe09cef52f52dfff611ff617a8efffbd20644bd43800239e0d59e9dc0014ecb5c8f4ddfff151a9bf7a6700044fc3a33d2f7ffde8312f5e95c001920fb48f49dfff79f1fe07a3f0004e4c76abd177ffde75e975e89bffe07e07e0f43e00091a2b3c7a1700044b22e23d077ffca751fc9e81
def chunk62 : List Term := unpackTerms 53 0x180023cfe0a9f7fc0018662bd6fbedfff7ddf1627def0004bfbd83bef37ffdf7190d9f75c0010a6810afb9e000c37be547dc700046b2662bedf80028c1978df6dbffe3681904fb5dfff63f63f67da6fffbec6195becf80028ce95d5f63c0010f5edfafb0e000c3ec1a07d7efffaf17633bebb800223d868df5bc0010b7e6ecfabe0008dda5207d56fffbe98457bea37ffd017f405f4fc00188b99fafa6dfff7d177567d2efffbe878b63e937ffcb7cb7c9f47c00147ae146fa2e000866ecd57d0f0004559aaf3e7f800241ba529f3dc0022222222f9ddfff7ccbfad7ce7000433766abe6f800313cf87df35c0014880522f98e00089c0c607cb7000433766abe57800314ff095f29bffeb50295ef92e000c565c877c8f0004763d59be4380022222221f1fbffef89ad8ef8de0008b5d3a17c66fff8c6a8dc3e2f80021b64151f15bffea53fa94f89dfff258bf257c46fffbe0d4453e1f7ffdf048261f0dbffe7d5b5fef84e000c624c3d7c1700046514e03e077ffdef7bdedf01
def chunk63 : List Term := unpackTerms 51 0x5fff7ff7ff77fff00043bccaabffb800300c0301ffbc00140782d0ffcdfff7fc7e777fcefffb425ed0bfe380023545241fedbffeff4f86aff5dfff1eca5637fa6fffbfcbd59bfcf7ffd571b431fe5bffefefefeeff0e00084655d97f7f00060728803fbb7ffd0eb66fdfdbc0010ad02fefece000f2b9d647f5f00042df9bb3fab7ffdfd1bd81fd3c00112358e6fe7e0009665ee17f3700060a92803f9780020f30021fc9c0014270ba6fe3e000c176d637f170004243d16bf878002385578dfc1bffefdcb2c6fdde000c1c00c17ee700043b3d5abf6f7ffdfb349cdfb5bffe1a8c536fd9dfff5e2ec677ec6fffbf5a5783f5f80028744e61fa9bffe6b74f02fd3dfff7e8bd1f7e96fffad40a57bf478003094c7a1fa1c0014408dc2fcfdfff7e6b0e87e76fffbf2d534bf337ffdf949c45f97c00109ddba6fc9dfff7e39ca47e470006160ff9bf1f800216fcdd9f8dc0012f684bcfc3dfff7e086077e1700061861863f0780028a7b3c5f81
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem checkedChunkGroup5 :
    (span 7680 128 = chunk60) ∧
    (span 7808 128 = chunk61) ∧
    (span 7936 128 = chunk62) ∧
    (span 8064 128 = chunk63) := by
  exact ⟨(by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel)⟩
def tail63 := chunk63 ++ []
theorem tail63_eq : span 8064 128 = tail63 := by simpa [tail63] using checkedChunkGroup5.2.2.2
def tail62 := chunk62 ++ tail63
theorem tail62_eq : span 7936 256 = tail62 := by
  rw [show 256 = 128+128 by decide,span_add,checkedChunkGroup5.2.2.1]
  exact congrArg (chunk62 ++ ·) tail63_eq
def tail61 := chunk61 ++ tail62
theorem tail61_eq : span 7808 384 = tail61 := by
  rw [show 384 = 128+256 by decide,span_add,checkedChunkGroup5.2.1]
  exact congrArg (chunk61 ++ ·) tail62_eq
def tail60 := chunk60 ++ tail61
theorem tail60_eq : span 7680 512 = tail60 := by
  rw [show 512 = 128+384 by decide,span_add,checkedChunkGroup5.1]
  exact congrArg (chunk60 ++ ·) tail61_eq
def tail59 := chunk59 ++ tail60
theorem tail59_eq : span 7552 640 = tail59 := by
  rw [show 640 = 128+512 by decide,span_add,checkedChunkGroup4.2.2.2.2.2.2.2.2.2.2.2]
  exact congrArg (chunk59 ++ ·) tail60_eq
def tail58 := chunk58 ++ tail59
theorem tail58_eq : span 7424 768 = tail58 := by
  rw [show 768 = 128+640 by decide,span_add,checkedChunkGroup4.2.2.2.2.2.2.2.2.2.2.1]
  exact congrArg (chunk58 ++ ·) tail59_eq
def tail57 := chunk57 ++ tail58
theorem tail57_eq : span 7296 896 = tail57 := by
  rw [show 896 = 128+768 by decide,span_add,checkedChunkGroup4.2.2.2.2.2.2.2.2.2.1]
  exact congrArg (chunk57 ++ ·) tail58_eq
def tail56 := chunk56 ++ tail57
theorem tail56_eq : span 7168 1024 = tail56 := by
  rw [show 1024 = 128+896 by decide,span_add,checkedChunkGroup4.2.2.2.2.2.2.2.2.1]
  exact congrArg (chunk56 ++ ·) tail57_eq
def tail55 := chunk55 ++ tail56
theorem tail55_eq : span 7040 1152 = tail55 := by
  rw [show 1152 = 128+1024 by decide,span_add,checkedChunkGroup4.2.2.2.2.2.2.2.1]
  exact congrArg (chunk55 ++ ·) tail56_eq
def tail54 := chunk54 ++ tail55
theorem tail54_eq : span 6912 1280 = tail54 := by
  rw [show 1280 = 128+1152 by decide,span_add,checkedChunkGroup4.2.2.2.2.2.2.1]
  exact congrArg (chunk54 ++ ·) tail55_eq
def tail53 := chunk53 ++ tail54
theorem tail53_eq : span 6784 1408 = tail53 := by
  rw [show 1408 = 128+1280 by decide,span_add,checkedChunkGroup4.2.2.2.2.2.1]
  exact congrArg (chunk53 ++ ·) tail54_eq
def tail52 := chunk52 ++ tail53
theorem tail52_eq : span 6656 1536 = tail52 := by
  rw [show 1536 = 128+1408 by decide,span_add,checkedChunkGroup4.2.2.2.2.1]
  exact congrArg (chunk52 ++ ·) tail53_eq
def tail51 := chunk51 ++ tail52
theorem tail51_eq : span 6528 1664 = tail51 := by
  rw [show 1664 = 128+1536 by decide,span_add,checkedChunkGroup4.2.2.2.1]
  exact congrArg (chunk51 ++ ·) tail52_eq
def tail50 := chunk50 ++ tail51
theorem tail50_eq : span 6400 1792 = tail50 := by
  rw [show 1792 = 128+1664 by decide,span_add,checkedChunkGroup4.2.2.1]
  exact congrArg (chunk50 ++ ·) tail51_eq
def tail49 := chunk49 ++ tail50
theorem tail49_eq : span 6272 1920 = tail49 := by
  rw [show 1920 = 128+1792 by decide,span_add,checkedChunkGroup4.2.1]
  exact congrArg (chunk49 ++ ·) tail50_eq
def tail48 := chunk48 ++ tail49
theorem tail48_eq : span 6144 2048 = tail48 := by
  rw [show 2048 = 128+1920 by decide,span_add,checkedChunkGroup4.1]
  exact congrArg (chunk48 ++ ·) tail49_eq
def tail47 := chunk47 ++ tail48
theorem tail47_eq : span 6016 2176 = tail47 := by
  rw [show 2176 = 128+2048 by decide,span_add,checkedChunkGroup3.2.2.2.2.2.2.2.2.2.2.2]
  exact congrArg (chunk47 ++ ·) tail48_eq
def tail46 := chunk46 ++ tail47
theorem tail46_eq : span 5888 2304 = tail46 := by
  rw [show 2304 = 128+2176 by decide,span_add,checkedChunkGroup3.2.2.2.2.2.2.2.2.2.2.1]
  exact congrArg (chunk46 ++ ·) tail47_eq
def tail45 := chunk45 ++ tail46
theorem tail45_eq : span 5760 2432 = tail45 := by
  rw [show 2432 = 128+2304 by decide,span_add,checkedChunkGroup3.2.2.2.2.2.2.2.2.2.1]
  exact congrArg (chunk45 ++ ·) tail46_eq
def tail44 := chunk44 ++ tail45
theorem tail44_eq : span 5632 2560 = tail44 := by
  rw [show 2560 = 128+2432 by decide,span_add,checkedChunkGroup3.2.2.2.2.2.2.2.2.1]
  exact congrArg (chunk44 ++ ·) tail45_eq
def tail43 := chunk43 ++ tail44
theorem tail43_eq : span 5504 2688 = tail43 := by
  rw [show 2688 = 128+2560 by decide,span_add,checkedChunkGroup3.2.2.2.2.2.2.2.1]
  exact congrArg (chunk43 ++ ·) tail44_eq
def tail42 := chunk42 ++ tail43
theorem tail42_eq : span 5376 2816 = tail42 := by
  rw [show 2816 = 128+2688 by decide,span_add,checkedChunkGroup3.2.2.2.2.2.2.1]
  exact congrArg (chunk42 ++ ·) tail43_eq
def tail41 := chunk41 ++ tail42
theorem tail41_eq : span 5248 2944 = tail41 := by
  rw [show 2944 = 128+2816 by decide,span_add,checkedChunkGroup3.2.2.2.2.2.1]
  exact congrArg (chunk41 ++ ·) tail42_eq
def tail40 := chunk40 ++ tail41
theorem tail40_eq : span 5120 3072 = tail40 := by
  rw [show 3072 = 128+2944 by decide,span_add,checkedChunkGroup3.2.2.2.2.1]
  exact congrArg (chunk40 ++ ·) tail41_eq
def tail39 := chunk39 ++ tail40
theorem tail39_eq : span 4992 3200 = tail39 := by
  rw [show 3200 = 128+3072 by decide,span_add,checkedChunkGroup3.2.2.2.1]
  exact congrArg (chunk39 ++ ·) tail40_eq
def tail38 := chunk38 ++ tail39
theorem tail38_eq : span 4864 3328 = tail38 := by
  rw [show 3328 = 128+3200 by decide,span_add,checkedChunkGroup3.2.2.1]
  exact congrArg (chunk38 ++ ·) tail39_eq
def tail37 := chunk37 ++ tail38
theorem tail37_eq : span 4736 3456 = tail37 := by
  rw [show 3456 = 128+3328 by decide,span_add,checkedChunkGroup3.2.1]
  exact congrArg (chunk37 ++ ·) tail38_eq
def tail36 := chunk36 ++ tail37
theorem tail36_eq : span 4608 3584 = tail36 := by
  rw [show 3584 = 128+3456 by decide,span_add,checkedChunkGroup3.1]
  exact congrArg (chunk36 ++ ·) tail37_eq
def tail35 := chunk35 ++ tail36
theorem tail35_eq : span 4480 3712 = tail35 := by
  rw [show 3712 = 128+3584 by decide,span_add,checkedChunkGroup2.2.2.2.2.2.2.2.2.2.2.2]
  exact congrArg (chunk35 ++ ·) tail36_eq
def tail34 := chunk34 ++ tail35
theorem tail34_eq : span 4352 3840 = tail34 := by
  rw [show 3840 = 128+3712 by decide,span_add,checkedChunkGroup2.2.2.2.2.2.2.2.2.2.2.1]
  exact congrArg (chunk34 ++ ·) tail35_eq
def tail33 := chunk33 ++ tail34
theorem tail33_eq : span 4224 3968 = tail33 := by
  rw [show 3968 = 128+3840 by decide,span_add,checkedChunkGroup2.2.2.2.2.2.2.2.2.2.1]
  exact congrArg (chunk33 ++ ·) tail34_eq
def tail32 := chunk32 ++ tail33
theorem tail32_eq : span 4096 4096 = tail32 := by
  rw [show 4096 = 128+3968 by decide,span_add,checkedChunkGroup2.2.2.2.2.2.2.2.2.1]
  exact congrArg (chunk32 ++ ·) tail33_eq
def tail31 := chunk31 ++ tail32
theorem tail31_eq : span 3968 4224 = tail31 := by
  rw [show 4224 = 128+4096 by decide,span_add,checkedChunkGroup2.2.2.2.2.2.2.2.1]
  exact congrArg (chunk31 ++ ·) tail32_eq
def tail30 := chunk30 ++ tail31
theorem tail30_eq : span 3840 4352 = tail30 := by
  rw [show 4352 = 128+4224 by decide,span_add,checkedChunkGroup2.2.2.2.2.2.2.1]
  exact congrArg (chunk30 ++ ·) tail31_eq
def tail29 := chunk29 ++ tail30
theorem tail29_eq : span 3712 4480 = tail29 := by
  rw [show 4480 = 128+4352 by decide,span_add,checkedChunkGroup2.2.2.2.2.2.1]
  exact congrArg (chunk29 ++ ·) tail30_eq
def tail28 := chunk28 ++ tail29
theorem tail28_eq : span 3584 4608 = tail28 := by
  rw [show 4608 = 128+4480 by decide,span_add,checkedChunkGroup2.2.2.2.2.1]
  exact congrArg (chunk28 ++ ·) tail29_eq
def tail27 := chunk27 ++ tail28
theorem tail27_eq : span 3456 4736 = tail27 := by
  rw [show 4736 = 128+4608 by decide,span_add,checkedChunkGroup2.2.2.2.1]
  exact congrArg (chunk27 ++ ·) tail28_eq
def tail26 := chunk26 ++ tail27
theorem tail26_eq : span 3328 4864 = tail26 := by
  rw [show 4864 = 128+4736 by decide,span_add,checkedChunkGroup2.2.2.1]
  exact congrArg (chunk26 ++ ·) tail27_eq
def tail25 := chunk25 ++ tail26
theorem tail25_eq : span 3200 4992 = tail25 := by
  rw [show 4992 = 128+4864 by decide,span_add,checkedChunkGroup2.2.1]
  exact congrArg (chunk25 ++ ·) tail26_eq
def tail24 := chunk24 ++ tail25
theorem tail24_eq : span 3072 5120 = tail24 := by
  rw [show 5120 = 128+4992 by decide,span_add,checkedChunkGroup2.1]
  exact congrArg (chunk24 ++ ·) tail25_eq
def tail23 := chunk23 ++ tail24
theorem tail23_eq : span 2944 5248 = tail23 := by
  rw [show 5248 = 128+5120 by decide,span_add,checkedChunkGroup1.2.2.2.2.2.2.2.2.2.2.2]
  exact congrArg (chunk23 ++ ·) tail24_eq
def tail22 := chunk22 ++ tail23
theorem tail22_eq : span 2816 5376 = tail22 := by
  rw [show 5376 = 128+5248 by decide,span_add,checkedChunkGroup1.2.2.2.2.2.2.2.2.2.2.1]
  exact congrArg (chunk22 ++ ·) tail23_eq
def tail21 := chunk21 ++ tail22
theorem tail21_eq : span 2688 5504 = tail21 := by
  rw [show 5504 = 128+5376 by decide,span_add,checkedChunkGroup1.2.2.2.2.2.2.2.2.2.1]
  exact congrArg (chunk21 ++ ·) tail22_eq
def tail20 := chunk20 ++ tail21
theorem tail20_eq : span 2560 5632 = tail20 := by
  rw [show 5632 = 128+5504 by decide,span_add,checkedChunkGroup1.2.2.2.2.2.2.2.2.1]
  exact congrArg (chunk20 ++ ·) tail21_eq
def tail19 := chunk19 ++ tail20
theorem tail19_eq : span 2432 5760 = tail19 := by
  rw [show 5760 = 128+5632 by decide,span_add,checkedChunkGroup1.2.2.2.2.2.2.2.1]
  exact congrArg (chunk19 ++ ·) tail20_eq
def tail18 := chunk18 ++ tail19
theorem tail18_eq : span 2304 5888 = tail18 := by
  rw [show 5888 = 128+5760 by decide,span_add,checkedChunkGroup1.2.2.2.2.2.2.1]
  exact congrArg (chunk18 ++ ·) tail19_eq
def tail17 := chunk17 ++ tail18
theorem tail17_eq : span 2176 6016 = tail17 := by
  rw [show 6016 = 128+5888 by decide,span_add,checkedChunkGroup1.2.2.2.2.2.1]
  exact congrArg (chunk17 ++ ·) tail18_eq
def tail16 := chunk16 ++ tail17
theorem tail16_eq : span 2048 6144 = tail16 := by
  rw [show 6144 = 128+6016 by decide,span_add,checkedChunkGroup1.2.2.2.2.1]
  exact congrArg (chunk16 ++ ·) tail17_eq
def tail15 := chunk15 ++ tail16
theorem tail15_eq : span 1920 6272 = tail15 := by
  rw [show 6272 = 128+6144 by decide,span_add,checkedChunkGroup1.2.2.2.1]
  exact congrArg (chunk15 ++ ·) tail16_eq
def tail14 := chunk14 ++ tail15
theorem tail14_eq : span 1792 6400 = tail14 := by
  rw [show 6400 = 128+6272 by decide,span_add,checkedChunkGroup1.2.2.1]
  exact congrArg (chunk14 ++ ·) tail15_eq
def tail13 := chunk13 ++ tail14
theorem tail13_eq : span 1664 6528 = tail13 := by
  rw [show 6528 = 128+6400 by decide,span_add,checkedChunkGroup1.2.1]
  exact congrArg (chunk13 ++ ·) tail14_eq
def tail12 := chunk12 ++ tail13
theorem tail12_eq : span 1536 6656 = tail12 := by
  rw [show 6656 = 128+6528 by decide,span_add,checkedChunkGroup1.1]
  exact congrArg (chunk12 ++ ·) tail13_eq
def tail11 := chunk11 ++ tail12
theorem tail11_eq : span 1408 6784 = tail11 := by
  rw [show 6784 = 128+6656 by decide,span_add,checkedChunkGroup0.2.2.2.2.2.2.2.2.2.2.2]
  exact congrArg (chunk11 ++ ·) tail12_eq
def tail10 := chunk10 ++ tail11
theorem tail10_eq : span 1280 6912 = tail10 := by
  rw [show 6912 = 128+6784 by decide,span_add,checkedChunkGroup0.2.2.2.2.2.2.2.2.2.2.1]
  exact congrArg (chunk10 ++ ·) tail11_eq
def tail9 := chunk9 ++ tail10
theorem tail9_eq : span 1152 7040 = tail9 := by
  rw [show 7040 = 128+6912 by decide,span_add,checkedChunkGroup0.2.2.2.2.2.2.2.2.2.1]
  exact congrArg (chunk9 ++ ·) tail10_eq
def tail8 := chunk8 ++ tail9
theorem tail8_eq : span 1024 7168 = tail8 := by
  rw [show 7168 = 128+7040 by decide,span_add,checkedChunkGroup0.2.2.2.2.2.2.2.2.1]
  exact congrArg (chunk8 ++ ·) tail9_eq
def tail7 := chunk7 ++ tail8
theorem tail7_eq : span 896 7296 = tail7 := by
  rw [show 7296 = 128+7168 by decide,span_add,checkedChunkGroup0.2.2.2.2.2.2.2.1]
  exact congrArg (chunk7 ++ ·) tail8_eq
def tail6 := chunk6 ++ tail7
theorem tail6_eq : span 768 7424 = tail6 := by
  rw [show 7424 = 128+7296 by decide,span_add,checkedChunkGroup0.2.2.2.2.2.2.1]
  exact congrArg (chunk6 ++ ·) tail7_eq
def tail5 := chunk5 ++ tail6
theorem tail5_eq : span 640 7552 = tail5 := by
  rw [show 7552 = 128+7424 by decide,span_add,checkedChunkGroup0.2.2.2.2.2.1]
  exact congrArg (chunk5 ++ ·) tail6_eq
def tail4 := chunk4 ++ tail5
theorem tail4_eq : span 512 7680 = tail4 := by
  rw [show 7680 = 128+7552 by decide,span_add,checkedChunkGroup0.2.2.2.2.1]
  exact congrArg (chunk4 ++ ·) tail5_eq
def tail3 := chunk3 ++ tail4
theorem tail3_eq : span 384 7808 = tail3 := by
  rw [show 7808 = 128+7680 by decide,span_add,checkedChunkGroup0.2.2.2.1]
  exact congrArg (chunk3 ++ ·) tail4_eq
def tail2 := chunk2 ++ tail3
theorem tail2_eq : span 256 7936 = tail2 := by
  rw [show 7936 = 128+7808 by decide,span_add,checkedChunkGroup0.2.2.1]
  exact congrArg (chunk2 ++ ·) tail3_eq
def tail1 := chunk1 ++ tail2
theorem tail1_eq : span 128 8064 = tail1 := by
  rw [show 8064 = 128+7936 by decide,span_add,checkedChunkGroup0.2.1]
  exact congrArg (chunk1 ++ ·) tail2_eq
def tail0 := chunk0 ++ tail1
theorem tail0_eq : span 0 8192 = tail0 := by
  rw [show 8192 = 128+8064 by decide,span_add,checkedChunkGroup0.1]
  exact congrArg (chunk0 ++ ·) tail1_eq
def lastBox : Box := ⟨-1916504527,-1916501219⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem last_eq : (sums tail0).neg = lastBox := by decide +kernel
def certified := tail0 ++ [(8193,lastBox)]
theorem certified_eq : all 8192 = certified := by rw [all,jump,tail0_eq,last_eq];rfl
end OddMobius.Table

namespace OddMobius
noncomputable section
open Real Set

private theorem positive_from_one (F D : ℝ → ℝ) (h : ∀ x, 1 ≤ x → HasDerivAt F (D x) x)
    (hp : ∀ x, 1 ≤ x → 0 ≤ D x) {t : ℝ} (ht : 1 ≤ t) : F 1 ≤ F t := by
  have hm : MonotoneOn F (Ici 1) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
    (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    (fun x hx => (h x (interior_subset hx)).hasDerivWithinAt) (fun x hx => hp x (interior_subset hx))
  exact hm (by simp) ht ht

theorem log_midpoint {t : ℝ} (ht : 1 ≤ t) :
    2*(t-1)/(t+1) ≤ log t ∧ log t ≤ (t-t⁻¹)/2 := by
  have lower (x : ℝ) (hx : 1 ≤ x) : HasDerivAt (fun y : ℝ => log y - 2*(y-1)/(y+1))
      ((x-1)^2/(x*(x+1)^2)) x := by
    have xx : x ≠ 0 := by linarith
    have xp : x+1 ≠ 0 := by linarith
    apply ((hasDerivAt_log xx).sub ((((hasDerivAt_id x).sub_const 1).const_mul 2).div ((hasDerivAt_id x).add_const 1) xp) ).congr_deriv
    dsimp; field_simp; ring
  have upper (x : ℝ) (hx : 1 ≤ x) : HasDerivAt (fun y : ℝ => (y-y⁻¹)/2-log y)
      ((x-1)^2/(2*x^2)) x := by
    have xx : x ≠ 0 := by linarith
    apply ((((hasDerivAt_id x).sub ((hasDerivAt_id x).inv xx)).div_const 2).sub (hasDerivAt_log xx) ).congr_deriv
    dsimp; field_simp; ring
  have l := positive_from_one _ _ lower (fun x hx => by
    have hx0 : 0 < x := by linarith
    positivity) ht
  have u := positive_from_one _ _ upper (fun x hx => by positivity) ht
  norm_num at l u
  constructor <;> linarith

def evenDefect (r : ℕ) := G (2*r)-log (2*r:ℝ)/2

theorem even_step (r : ℕ) (hr : 0 < r) :
    0 ≤ evenDefect r - evenDefect (r+1) ∧
    evenDefect r - evenDefect (r+1) ≤ 1/(4*(2*r:ℝ)^2)-1/(4*(2*(r+1):ℝ)^2) := by
  have hg : G (2*(r+1))=G (2*r)+(2*(r:ℝ)+1)⁻¹ := by
    rw [show 2*(r+1)=2*r+1+1 by omega,G_succ,G_succ]
    have hodd : Odd (2*r+1) := ⟨r,rfl⟩
    have heven : ¬ Odd (2*r+1+1) := by rw [Nat.odd_iff]; omega
    simp [oddInv,hodd,heven]
  let a := 2*(r:ℝ)
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : 0 < a+1 := by linarith
  have ha2 : 0 < a+2 := by linarith
  have hratio : 1 ≤ (a+2)/a := by rw [le_div_iff₀ ha]; linarith
  obtain ⟨hl,hu⟩ := log_midpoint hratio
  rw [log_div ha2.ne' ha.ne'] at hl hu
  have h1 : 2*((a+2)/a-1)/((a+2)/a+1) = 2/(a+1) := by field_simp; ring
  have h2 : ((a+2)/a-((a+2)/a)⁻¹)/2 = 1/a+1/(a+2) := by field_simp; ring
  rw [h1] at hl
  rw [h2] at hu
  unfold evenDefect
  rw [hg]
  push_cast
  rw [show 2*((r:ℝ)+1)=a+2 by dsimp [a]; ring]
  change 0 ≤ G (2*r)-log a/2-(G (2*r)+(a+1)⁻¹-log (a+2)/2) ∧ _
  have h3 : (1/a+1/(a+2))/2-(a+1)⁻¹ ≤ 1/(4*a^2)-1/(4*(a+2)^2) := by
    field_simp
    nlinarith [sq_nonneg a, mul_nonneg ha.le (sq_nonneg a)]
  rw [div_eq_mul_inv 2] at hl
  constructor <;> linarith

theorem even_comparison {r s : ℕ} (hr : 0 < r) (hrs : r ≤ s) :
    0 ≤ evenDefect r-evenDefect s ∧ evenDefect r-evenDefect s ≤
       1/(4*(2*r:ℝ)^2)-1/(4*(2*s:ℝ)^2) := by
  induction s,hrs using Nat.le_induction with
  | base => simp
  | succ s hs ih =>
    obtain ⟨l,u⟩ := even_step s (hr.trans_le hs)
    push_cast
    constructor <;> linarith [ih.1,ih.2]

end
end OddMobius

namespace OddMobius
open Real
noncomputable section

def evenIndex (n : ℕ) := (n+1)/2

theorem to_even (n : ℕ) : G n = G (2*evenIndex n) := by
  have h : n=2*evenIndex n ∨ n+1=2*evenIndex n := by unfold evenIndex; omega
  rcases h with h|h
  · exact congrArg G h
  · have he : ¬Odd (n+1) := by rw [h,Nat.odd_iff]; omega
    rw [← h,G_succ]; simp [oddInv,he]

theorem log_near {v z : ℝ} (hz : 31 ≤ z) (l : z-1 ≤ v) (u : v ≤ z+1) :
    |log v-log z| ≤ (26/25)/z ∧ 1/(4*v^2) ≤ (1/50)/z := by
  have hp : 0 < z := by linarith
  have hv : 0 < v := by linarith
  have invb : 1/v ≤ (26/25)/z := by rw [div_le_div_iff₀ hv hp]; linarith
  have zb : 1/z ≤ (26/25)/z := by gcongr <;> norm_num
  constructor
  · rcases le_total v z with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr (log_le_log hv h)),neg_sub]
      apply (log_ratio hv h).trans
      apply le_trans _ invb
      gcongr; linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log hp h))]
      apply (log_ratio hp h).trans
      apply le_trans _ zb
      gcongr; linarith
  · rw [div_le_div_iff₀ (by positivity) hp]
    nlinarith [mul_nonneg (show 0 ≤ v-30 by linarith) hv.le]

theorem entry_data {x d : ℕ} (hd : 0 < d) (hx : 31*d ≤ x) :
    let r := evenIndex (x/d)
    0 < r ∧ |log (2*r:ℝ)-log ((x:ℝ)/d)| ≤ (26/25)/((x:ℝ)/d) ∧
    1/(4*(2*r:ℝ)^2) ≤ (1/50)/((x:ℝ)/d) := by
  let q := x/d
  let r := evenIndex q
  have hq : 31 ≤ q := (Nat.le_div_iff_mul_le hd).mpr hx
  have hlow : q ≤ 2*r := by dsimp [r,evenIndex]; omega
  have hupp : 2*r ≤ q+1 := by dsimp [r,evenIndex]; omega
  have hdr : 0 < (d:ℝ) := by exact_mod_cast hd
  have xl : (q:ℝ) ≤ (x:ℝ)/d := (le_div_iff₀ hdr).mpr (by exact_mod_cast Nat.div_mul_le_self x d)
  have xu : (x:ℝ)/d < q+1 := (div_lt_iff₀ hdr).mpr (by exact_mod_cast (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self q))
  have l : (q:ℝ) ≤ 2*r := by exact_mod_cast hlow
  have u : 2*(r:ℝ) ≤ q+1 := by exact_mod_cast hupp
  exact ⟨by change 0<r; omega,log_near ((show (31:ℝ) ≤ q by exact_mod_cast hq).trans xl)
    (by linarith) (by linarith)⟩

theorem entry_difference {x y d : ℕ} (hd : 0 < d) (hx : 31*d ≤ x) (hxy : x ≤ y) :
    |G (x/d)-G (y/d)-(log (x:ℝ)-log (y:ℝ))/2| ≤
      (54/100:ℝ)*(d:ℝ)/(x:ℝ)+(54/100:ℝ)*(d:ℝ)/(y:ℝ) := by
  let r := evenIndex (x/d)
  let s := evenIndex (y/d)
  obtain ⟨hr,lx,ux⟩ := entry_data hd hx
  obtain ⟨_,ly,_⟩ := entry_data hd (hx.trans hxy)
  have hrs : r ≤ s := by unfold r s evenIndex; have hh : x/d ≤ y/d := Nat.div_le_div_right hxy; omega
  obtain ⟨h0,h1⟩ := even_comparison hr hrs
  have he : 0 ≤ 1/(4*(2*(s:ℝ))^2) := by positivity
  change 0 ≤ evenDefect r-evenDefect s at h0
  change evenDefect r-evenDefect s ≤ _ at h1
  have h2 := h1.trans (sub_le_self _ he)
  have hdr : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hxr : (x:ℝ) ≠ 0 := by exact_mod_cast (show x≠0 by omega)
  have hyr : (y:ℝ) ≠ 0 := by exact_mod_cast (show y≠0 by omega)
  have hlx := abs_le.mp lx
  have hly := abs_le.mp ly
  rw [log_div hxr hdr] at hlx
  rw [log_div hyr hdr] at hly
  simp only [div_div_eq_mul_div] at ux hlx hly
  change 1/(4*(2*(r:ℝ))^2) ≤ _ at ux
  have hu := h2.trans ux
  unfold evenDefect at h0 hu
  rw [to_even (x/d),to_even (y/d),abs_le]
  change _ ≤ G (2*r)-G (2*s)-_ ∧ G (2*r)-G (2*s)-_ ≤ _
  change -(26/25*(d:ℝ)/x) ≤ log (2*(r:ℝ))-(log x-log d) ∧ _ at hlx
  change -(26/25*(d:ℝ)/y) ≤ log (2*(s:ℝ))-(log y-log d) ∧ _ at hly
  have yp : 0 ≤ (d:ℝ)/(y:ℝ) := by positivity
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv] at hlx hly hu yp ⊢
  constructor <;> linarith [hlx.1,hlx.2,hly.1,hly.2]

end
end OddMobius

namespace OddMobius
open Real
noncomputable section

theorem harmonic_interpolate {r q b : ℕ} (hq : 0<q) (hqle : q*2^b ≤ r) :
    let z := (r:ℝ)/((q:ℝ)*2^b)
    b*(6931471803/20000000000:ℝ)+(z-1)/(z+1)-1/(16*(q:ℝ)^2) ≤ G (2*r)-G (2*q) ∧
    G (2*r)-G (2*q) ≤ b*(6931471808/20000000000:ℝ)+(z-z⁻¹)/4 := by
  let z := (r:ℝ)/((q:ℝ)*2^b)
  have hbr : 0 < (2:ℝ)^b := by positivity
  have hb : 0 < (2:ℕ)^b := by positivity
  have hqr : (0:ℝ)<q := by exact_mod_cast hq
  have hq' := (Nat.le_mul_of_pos_right q hb).trans hqle
  have hrr : (0:ℝ)<r := by exact_mod_cast hq.trans_le hq'
  have hrat : 1 ≤ z := (le_div_iff₀ (mul_pos hqr hbr)).mpr (by rw [one_mul];exact_mod_cast hqle)
  have hlog : log (2*(r:ℝ)) - log (2*(q:ℝ)) = (b:ℝ)*log 2+log z := by
    simp only [z,log_div hrr.ne' (mul_pos hqr hbr).ne',log_mul hqr.ne' hbr.ne',
      log_mul (by norm_num : (2:ℝ)≠0) hrr.ne',log_mul (by norm_num : (2:ℝ)≠0) hqr.ne',log_pow]
    ring
  obtain ⟨l,u⟩ := log_midpoint hrat
  obtain ⟨lo,hi⟩ := even_comparison hq hq'
  have hh := hi.trans (sub_le_self _ (by positivity))
  rw [show 4*(2*(q:ℝ))^2=16*q^2 by ring] at hh
  unfold evenDefect at lo hh
  have l2 : (6931471803/20000000000:ℝ) ≤ log 2/2 := by linarith only [log_two_gt_d9]
  have u2 : log 2/2 ≤ (6931471808/20000000000:ℝ) := by linarith only [log_two_lt_d9]
  have bl := mul_le_mul_of_nonneg_left l2 (Nat.cast_nonneg (α:=ℝ) b)
  have bu := mul_le_mul_of_nonneg_left u2 (Nat.cast_nonneg (α:=ℝ) b)
  change _ + (z-1)/(z+1)-_ ≤ _ ∧ _ ≤ _+(z-z⁻¹)/4
  rw [mul_div_assoc] at l
  constructor <;> linarith

end

def compactG (get : ℕ → Box) (t : ℕ) : Box :=
  let r := (t+1)/2
  if r ≤ 1024 then get r else
  let b := Nat.log2 ((r-1)/1024)+1
  let q := r/(2^b)
  if 0<q ∧ q≤1024 then
    let z := (r:ℚ)/((q:ℚ)*2^b)
    let l := (Box.round (b*(6931471803/20000000000:ℚ)+(z-1)/(z+1)-1/(16*(q:ℚ)^2))).low
    let u := (Box.round (b*(6931471808/20000000000:ℚ)+(z-z⁻¹)/4)).high
    (get q).plus ⟨l,u⟩
  else smallG t

theorem compactG_fits (get : ℕ → Box) (ok : ∀ i≤1024,(get i).Fits (G (2*i))) (t : ℕ) :
    (compactG get t).Fits (G t) := by
  let r := (t+1)/2
  let b := Nat.log2 ((r-1)/1024)+1
  let q := r/2^b
  let z := (r:ℚ)/((q:ℚ)*2^b)
  have he : G t=G (2*r) := to_even t
  by_cases ht : r ≤ 1024
  · simpa only [compactG,show (t+1)/2=r from rfl,if_pos ht,he] using ok r ht
  change Box.Fits (if r≤1024 then _ else if 0<q ∧ q≤1024 then _ else _) (G t)
  rw [if_neg ht]
  split_ifs with hv
  · have a := harmonic_interpolate (b:=b) hv.1 (Nat.div_mul_le_self r (2^b))
    let l := b*(6931471803/20000000000:ℚ)+(z-1)/(z+1)-1/(16*(q:ℚ)^2)
    let u := b*(6931471808/20000000000:ℚ)+(z-z⁻¹)/4
    have hL : (l:ℝ) ≤ G (2*r)-G (2*q) := by simpa [l,z] using a.1
    have hU : G (2*r)-G (2*q) ≤ (u:ℝ) := by simpa [u,z] using a.2
    have hrect : (⟨(Box.round l).low,(Box.round u).high⟩:Box).Fits (G (2*r)-G (2*q)) :=
      ⟨(Box.round_fits l).1.trans (mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg _)),
        (mul_le_mul_of_nonneg_right hU (Nat.cast_nonneg _)).trans (Box.round_fits u).2⟩
    have out := Box.plus_fits (ok q hv.2) hrect
    rw [show G (2*q)+(G (2*r)-G (2*q))=G t by linarith] at out
    exact out
  · exact smallG_fits t

end OddMobius

namespace OddMobius

def harmonicCode : Nat := 0x4728ec418394728ec4143a4726ec017b84726ec013ba4724eb413364724eb40f394722ea006ae4722ea002b24720e83ee184720e83ea1d471ee5fc56a471ee5fc170471ce338896471ce33849d471adff338b471adff2f934718dc2c2364718dc2be3f4716d7e30804716d7e2c8a4714d317a4f4714d31765a4712cdc9b864712cdc97924710c7f90044710c7f8c11470ec1a53a7470ec1a4fb5470cbace248470cbacde57470ab3737bd470ab3733cd4708ab94fda4708ab94beb4706a33266f4706a33228147049a4b74847049a4b35b470290dfe2f470290dfa43470086ef6eb470086ef30046fe7c79d3f46fe7c7995546fc717eceb46fc717e90246fa65fe1ab46fa65fddc346f859f773946f859f735246f64d6a94b46f64d6a56546f4405739446f44056faf46f232bd1c346f232bcddf46f0249bf8546f0249bba246ee15f388346ee15f34a146ec06c386246ec06c348146e9f70bac446e9f70b6e446e7e6cbb4846e7e6cb76946e5d60358946e5d6031ab46e3c4b251f46e3c4b214246e1b2d859f46e1b2d81c346dfa07529a46dfa074ebf46dd8d8879d46dd8d883c346db7a1203346db7a11c5a46d966117e246d9661140a46d75186a2e46d7518665746d53c7129746d53c70ec146d326d0c9846d326d08c346d110a53ab46d110a4fd746cef9ee34446cef9edf7146cce2ab6d546cce2ab30346cacadc9cc46cacadc5fb46c8b28179446c8b2813c446c69999b9346c699997c446c4802512c46c48024d5e46c266233bf46c26622ff246c04b93ea846c04b93adc46be3076d3f46be307697446bc14cbad946bc14cb70f46b9f8922c746b9f891efe46b7dbca05546b7dbc9c8d46b5be72ecd46b5be72b0646b3a08c97546b3a08c5af46b18216b8f46b182167ca46af631105946af6310c9546ad437b30d46ad437af4a46ab2354ee146ab2354b1f46a9029df0946a9029db4846a6e155eb346a6e155af346a4bf7c90b46a4bf7c54c46a29d1193746a29d1157946a07a14a5b46a07a1469e469e5685797469e56853db469c3263c05469c326384a469a0daf2be469a0daef044697e8676d54697e86731c4695c28c3594695c28bfa146939c1d35646939c1cf9f4691751a1d446917519e1e468f4d829d7468f4d82622468d255665e468d25562aa468afc95265468afc94eb24688d33e8e34688d33e5314686a9524cb4686a95211a46847ed010d46847ecfd5d468253b7894468253b74e54680280864746802808299467dfbc2509467dfbc215c467bcee4fb9467bcee4c0d4679a1701314679a16fd86467773634484677736309e467544be3cf467544be02646731580a95467315806ed4670e5aa3634670e5a9fbc466eb53a8ff466eb53a559466c8431629466c8431284466a528e59e466a528e1fa4668205121746682050e744665ed796474665ed792a54663ba06cdf4663ba0693e466185f9089466185f8ce9465f514fbec465f514f84d465d1c0a9ab465d1c0a60d465ae629464465ae6290c74658afab6b04658afab31446567890b2446567890789465440d8c51465440d88b7465208834c34652088312a464fcf8ff01464fcf8fb69464d95fe58e464d95fe1f7464b5bce2e8464b5bcdf52464920ff189464920fedf44646e590be74646e5908534644a982c714644a9828de46426cd4d9346426cd4a0146402f869b546402f86624463df197b38463df1977a8463bb307c7b463bb3078ec463973d67d6463973d64484637340379d463734034104634f38e6204634f38e2944632b276da94632b276a1e463070bc87e463070bc4f4462e2e5f0e0462e2e5ed57462beb5e10a462beb5dd824629a7b93344629a7b8fad462763701904627636fe0a46251e8264b46251e822c64622d8efb8e4622d8ef80a462092b7b7b462092b77f8461e4bda031461e4bd9caf461c04563c9461c04560484619bc2c0584619bc2bcd84617735afec4617735ac6d461529e2c90461529e29124612dfc30484612dfc2ccb461094fb514461094fb198460e498b4ef460e498b174460bfd729ce460bfd726544609b0b0da14609b0b0a2846076345a54460763456dc460515309cc460515306554602c6715e94602c671273460077078864600770751145fe26f2b7a45fe26f280645fbd63289545fbd63252245f984c69a145f984c662f45f732ae86545f732ae4f445f4dfe9ea145f4dfe9b3145f28c7860f45f28c782a045f0385986545f038594f745ede38cf5345ede38cbe645eb8e1248245eb8e1211645e937e919845e937e8e2d45e6e11103445e6e110cca45e489899ef45e4898968645e2315285e45e231524f645dfd86b50e45dfd86b1a745dd7ed398845dd7ed362245db248af4f45db248abea45d8c990fe145d8c990c7d45d66de54b445d66de515145d4118773a45d411873d845d1b4770df45d1b476d7e45cf56b3b0945cf56b37a945ccf83cf1845ccf83cbb945ca991266745ca991230945c83933a4945c839336ec45c5d8a040d45c5d8a00b145c37757cfc45c377579a145c11559e5745c11559afd45beb2a615b45beb2a5e0245bc4f3bf3f45bc4f3bbe745b9eb1b13245b9eb1addb45b7864305f45b78642d0945b520b35e945b520b329445b2ba6baef45b2ba6b79b45b0536b88745b0536b53445adebb27c445adebb247245ab83401b045ab833fe5f45a91a13f5045a91a13c0045a6b02d9a245a6b02d65345a4458c99f45a4458c65145a1da3083845a1da304eb459f6e18e59459f6e18b0d459d01454e7459d014519c459a93b54c0459a93b5176459825686bc459825683734595b65e3ac4595b65e0644593469645b459346961144590d61018d4590d60fe47458e64cb400458e64cb0bb458bf2c746b458bf2c712745898003b7e4589800383b45870c801e345870c7fea14584983c03c4584983bcfb45822336f2645822336be6457fad70735457fad703f6457d36e80f8457d36e7dba457abf9d4f7457abf9d1ba4578478fbb24578478f8764575cebeda24575cebea674573552a33a4573552a0004570dad14e64570dad11ad456e5fb3b0a456e5fb37d2456be3d0e04456be3d0acd4569672862a456967282f44566e9b9bcb4566e9b989645646b8472f45646b843fb4561ec880974561ec87d64455f6cc403d455f6cc3d0b455cec37e52455cec37b21455a6ae3301455a6ae2fd14557e8c566e4557e8c533f455565de0b5455565ddd874552e22c9eb4552e22c6be45505db0a1d45505db06f1454dd869950454dd869625454b5256f83454b5256c594548cb784ac4548cb78183454643cd0ba454643ccd924543bb54b944543bb5486d4541320ed1a4541320e9f4453ea7fad24453ea7fa9ff453c1d18381453c1d1805d453991667fa453991664d7453704e524f453704e4f2d45347793a39453477937184531e9717684531e971448452f5a7e185452f5a7de66452ccab9030452ccab8d12452a3a21b01452a3a217e44527a8b798a4527a8b766e4525167a3524525167a03745228368fd945228368cbf451fef83698451fef8337f451d5ac8efd451d5ac8be5451ac539071451ac538d5a45182ed325245182ed2f3c45159796bf6451597968e14512ff834ac4512ff83198451066983ba451066980a7450dccd505d450dccd4d4b450b32391c9450b3238eb8450896c3f2a450896c3c1a4505fa74fa44505fa74c9545035d4ba5245035d4b7444500bf476454500bf4733844fe2067a8744fe206777b44fb80abe1844fb80abb0d44f8e0137ef44f8e0134e544f63e9defb44f63e9dbf244f39c4aa2244f39c4a71a44f0f91904044f0f918d3944ee550882944ee550852344ebb0188a744ebb0185a244e90a4887c44e90a4857844e66397e6044e66397b5d44e3bc0610244e3bc05e0044e1139270744e1139240644de6a3c70c44de6a3c40c44dbc0037a344dbc0034a444d914e6f5644d914e6c5844d668e64a544d668e61a844d3bc00e0744d3bc00b0b44d10e361e844d10e35eed44ce5f856ac44ce5f853b244cbafee2ac44cbafedfb344c8ff6fc3844c8ff6f94044c64e0999644c64e0969f44c39bbb10344c39bbae0d44c0e8838b044c0e8835bb44be34626c644be34623d244bb7f5716444bb7f56e7144b8c960e9d44b8c960bab44b6127f47c44b6127f18b44b35ab190144b35ab161144b0a1f722244b0a1f6f3344ade84f5cb44ade84f2dd44ab2db99dd44ab2db96f044a8723542f44a8723514344a5b5c1a8d44a5b5c17a244a2f85e2ba44a2f85dfd044a03a0a26d44a03a09f84449d7ac4f53449d7ac4c6b449aba8df0e449aba8dc274497f9647354497f96444f44953747d5644953747a71449274376f24492743740e448fb032981448fb03269e448ceb38a6f448ceb3878d448a2548f1d448a2548c3c44875e62ce044875e62a0044849685904448496856254481cdb08c94481cdb05eb447f03e3163447f03e2e86447c391c7fc447c391c52044796d5c1b144796d5bed64476a0a13954476a0a10bb4473d2eb2af4473d2eafd6447104393fa44710439122446e348ac66446e348a98f446b63df0d7446b63dee0144689235625446892353504465bf8d11d4465bf8ce494462ebe56804462ebe53ad4460173db024460173d830445d419534d445d419507c445a6aeb3fc445a6aeb12c4457933f1a14457933eed24454ba900c04454ba8fdf24451e0dd5d04451e0dd303444f062653e444f0626272444c2a6a369444c2a6a09e44494da84a344494da81d944466fdfd3344466fdfa6a444391101534443910fe8b4440b13852f4440b138268443dd057ce8443dd057a22443aee6dc91443aee6d9cc44380b7983144380b7956d4435277a3c04435277a0fd4432426f32c4432426f06a442f5c57a54442f5c57793442c7532d09442c7532a4944298cfff1144298cffc524426a3be4234426a3be1654423b96cfe94423b96cd2c4420ce0b5ff4420ce0b343441de1989f5441de19873a441af413f4c441af413c924418057c9774418057c6be441515d1bdc441515d1924441225129d34412251271c440f333e6a6440f333e3f0440c4054590440c40542db44094c539bf44094c5370b4406573b6534406573b3a04403610ae5d4403610abab440069c14df440069c122e43fd715dcce43fd715da1e43fa77df91043fa77df66143f77d45c7b43f77d459cd43f4818f9d843f4818f72b43f184bc3e143f184bc13543ee86cad4043ee86caa9543eb87ba89143eb87ba5e743e8878a86043e8878a5b743e58639f2b43e58639c8343e283c7f6143e283c7cba43df8033b6043df80338ba43dc7b7c57743dc7b7c2d243d975a0fe743d975a0d4343d66ea0cdf43d66ea0a3c43d3667ae8143d3667abdf43d05d2e6dd43d05d2e43c43cd52ba7f443cd52ba55443ca471e3b743ca471e11843c73a58c0743c73a5896943c42c692b543c42c6901843c11d4e98143c11d4e6e543be0d0821b43be0d07f8043bafb94e2343bafb94b8943b7e8f3f2843b7e8f3c8f43b4d5246a843b4d52441043b1c02561043b1c02537943aea9f5ebe43aea9f5c2843ab92951fd43ab9294f6843a87a0210843a87a01e7443a5603bd0843a5603ba7543a2454171643a24541484439f2912038439f2911da7439c0bac964439c0bac6d44398ed1037e4398ed100ef4395cd3bf574395cd3bcc94392ac2edb04392ac2eb23438f89e7f37438f89e7cab438c6666489438c66661fe438941a8e2f438941a8ba543861baeca243861baea194382f4770474382f476dbf437fcc00971437fcc006ea437ca24a860437ca24a5da43797753d4343797753abe43764b1b83443764b1b5b043731da093b43731da06b8436feee204d436feee1dcb436cbeded4c436cbedeacb43698d9600743698d95d8743665b0683843665b065b94363272f5874363272f309435ff20f788435ff20f50b435cbba5dba435cbba5b3e435983f178a435983f150f43564af145043564af11d6435310a4351435310a40d8434fd5093bb434fd509143434c981f4aa434c981f233434959e5525434959e52af43461a5a41d43461a5a1a84342d97d0704342d97cdfc433f974c8e6433f974c673433c53c7c33433c53c79c143390eed8f443390eed6834335c8bcdb24335c8bcb42433281348e043328134671432f38538dc432f385366e432bee18bee432bee189814328a2830474328a282ddb43255591404432555911994322074252a432207422c0431eb7951a8431eb794f3f431b6688757431b66884ef4318141b3fa4318141b1934314c04c53c4314c04c2d643116b1a8b243116b1a64d430e1484bd9430e1484975430abc89c18430abc899b5430763286be4307632845c4304085f9024304085f6a14300ac2e0044300ac2dda442fd4e928cc42fd4e9266d42f9ef8c04a42f9ef8bdec42f68f1935642f68f190f942f32d38eaf42f32d38c5342efc9e9efc42efc9e9ca142ec652b0cc42ec652ae7242e8fefb09542e8fefae3c42e59758ab442e5975885c42e22e42b6c42e22e4291542dec3b7ee742dec3b7c9142db57b713642db57b6ee142d7ea3ee5142d7ea3ebfd42d47b4e21542d47b4dfc242d10ae384642d10ae35f442cd98fdc8d42cd98fda3c42ca259ba7942ca259b82942c6b0bbd7f42c6b0bbb3042c33a5d0f842c33a5ceaa42bfc27e02442bfc27ddd742bc491d62742bc491d3db42b8ce39e0942b8ce39bbe42b551d22b842b551d206e42b1d3e4f0542b1d3e4cbc42ae5470da742ae5470b5f42aad37493742aad3746f042a750eec3442a750ee9ee42a3ccde0ff42a3ccddeba42a047411dc42a04740f98429cc0168f4429cc0166b14299375d0534299375ce114295ad131e64295ad12fa54292213777e4292213753e428e93c8acf428e93c8890428b04c556d428b04c532f4287742c0d14287742be944283e1fb6534283e1fb41742804e31f2f42804e31cf4427cb8ce480427cb8ce246427921cef44427921ced0b4275893285a427589326224271eef78814271eef764a426e531c859426e531c623426ab5a0062426ab59fe2d426716808fb426716806c7426375bca65426375bc832425fd352cc0425fd352a8e425c2f4180a425c2f415d942588987422425889871f24254e2228c54254e22269642513911d8f42513911b61424d8e539fa424d8e537cd4249e1e655e4249e1e6332424633c86f2424633c84c7424283f85cb424283f83a1423ed2748da423ed2746b1423b1f3b6ed423b1f3b4c542376a4b6b142376a4b48a4233b3a2eaf4233b3a2c89422ffb4054b422ffb40326422c41220c7422c4121ea3422885467404228854651d4224c7abeaf4224c7abc8d42210850ce942210850ac8421d473379d421d473357d42198452456421984522374215bfab8784215bfab65a4211f93d9434211f93d726420e3106bd1420e31069b5420a6705514420a67052f942069b379da42069b377c04202cd9bec84202cd9bcaf41fefe3085d41fefe3064541fb2cf3af141fb2cf38da41f759e3ab341f759e389d41f384febac41f384fe99741efae431ba41efae42fa641ebd5af09541ebd5aee8241e7fb40bcb41e7fb409b941e41ef66c141e41ef64b041e040ce4b241e040ce2a241dc60c68b141dc60c66a241d87edd5a441d87edd39641d49b10e4941d49b10c3c41d0b55f53241d0b55f32641cccdc6cc641cccdc6abb41c8e44574141c8e44553741c4f8d96b341c4f8d94aa41c10b80d0141c10b80af941bd1c39be141bd1c399da41b92b024df41b92b022d941b537d895841b537d875341b142baa7c41b142ba87841ad4ba694e41ad4ba674b41a9529a6a241a9529a4a041a5579431e41a5579411d41a15a91f3841a15a91d38419d5b91b38419d5b9193941995a9173641995a915384195578f31a4195578f11d41915288e9c41915288ca0418d4b7c942418d4b7c7474189426826241894268068418537499204185374972741812a1ec6e41812a1ea76417d1ae5b0c417d1ae59154179099c3884179099c1924174f64043b4174f6402464170e0cfb4c4170e0cf958416cc9486ad416cc9484ba4168afa841c4168afa822a416493ed123416493ecf3241607614b1741607614927415c561cf15415c561cd2641583403a074158340381941540fc689e41540fc66b1414fe963756414fe96356a414bc0d8272414bc0d8087414796225fe414796224144143693fdcd4143693fbe4413f3a2e57b413f3a2e393413b08eb869413b08eb6824136d5751bf4136d574fd941329fc8c6b41329fc8a86412e67e431f412e67e413b412a2dc5054412a2dc4e714125f168e464125f168c644121b2cd6f64121b2cd515411d71f0427411d71f024741192ecef5f41192eced804114e9671e84114e96700a4110a1b64cc4110a1b62ef410c57ba0d7410c57b9efb41080b6fe9741080b6fcbc4103bcd56584103bcd547e40ff6be802740ff6be7e4e40fb18a53d140fb18a51f940f6c30a8e040f6c30a70940f26b1569e40f26b154c840ee10c341140ee10c323c40e9b4117fc40e9b41162840e554fd8df40e554fd70c40e0f384cf540e0f384b2340dc8fa4a3640dc8fa486540d8295a65340d8295a48340d3c0a36b840d3c0a34e940cf557d08a40cf557cebc40cae7e48a640cae7e46d940c677d73a340c677d71d740c205525ce40c2055240340bd905332c40bd905316240b918d6f7940b918d6db040b49edae2440b49edac5c40b0225c25440b0225c08d40aba357ee240aba357d1c40a721cb65d40a721cb49840a29db3b0540a29db3941409e170decd409e170dd0a40998dd735a40998dd71984095020ca024095020c841409073ab3cb409073ab20b408be2b016b408be2affac40874f1834640874f181884082b8e096f4082b8e07b2407e20063a6407e20061ea4079848615840798485f9d4074e65d19d4074e65cfe3407045883384070458817f406ba204498406ba2042e04066fbce3d44066fbce21d406252e2ead406252e2cf7405da73f28b405da73f0d64058f8dfc7d4058f8dfac9405447c1939405447c1786404f93e151b404f93e1369404add3bc23404add3ba72404623cd9f5404623cd845404167939d840416793829403ca88a6b5403ca88a5074037e6aeb174037e6ae96a403321fd129403321fcf7d402e5a722b5402e5a7210a4029900a9244029900a77a4024c2c2d7e4024c2c2bd5401ff297865401ff2976bd401b1f85219401b1f8507240164988274401649880ce4011709d0eb4011709cf46400c94c048b400c94c02e74007b5ee3f84007b5ee2554002d42356f4002d4233cd3ffdef5bec33ffdef5bd223ff9079455a3ff907943ba3ff41cc8e2f3ff41cc8c903fef2ef5dd13fef2ef5c333fea3e1785f3fea3e176c23fe54a2a18a3fe54a29fee3fe05329c923fe05329af73fdb5912c473fdb5912aad3fd65be13053fd65be116c3fd15b912b43fd15b9111c3fcc581ecc93fcc581eb323fc751862433fc751860ad3fc247c33a83fc247c32133fbd3ad21083fbd3ad1f743fb82aae9f83fb82aae8653fb31754d933fb31754c013fae00c0a793fae00c08e83fa8e6edecb3fa8e6edd3b3fa3c9d882e3fa3c9d869f3f9ea97c3c63f9ea97c2383f9985d4e363f9985d4ca93f945ede39f3f945ede2133f8f3493fa03f8f3493e153f8a06f1d513f8a06f1bc73f84d5f37453f84d5f35bc3f7fa1947883f7fa1946003f7a69d079c3f7a69d06153f752ea307a3f752ea2ef43f6ff007a8e3f6ff0079093f6aadf9db73f6aadf9c333f6568751463f656874fc33f601f74bfc3f601f74a7a3f5ad2f44093f5ad2f42883f5582eef083f5582eed883f502f602013f502f600823f4ad8431663f4ad842fe83f457d931103f457d92f933f401f4b43f3f401f4b2c33f3abd66d9a3f3abd66c1f3f3557e0f293f3557e0daf3f2feeb4a573f2feeb48de3f2a81dcfef3f2a81dce773f25115501a3f251154ea33f1f9d17a5e3f1f9d178e83f1a251fd9d3f1a251fc283f14a9688103f14a96869c3f0f29ec74a3f0f29ec5d73f09a6a68313f09a6a66bf3f041f917003f041f9158f3efe94a7f453efe94a7dd53ef905e4bdc3ef905e4a6d3ef373426f03ef373425823eeddcbb9f83eeddcbb88b3ee8424adb63ee8424ac4a3ee2a3eaa333ee2a3ea8c83edd01956be3edd01955543ed75b459eb3ed75b458823ed1b0f59903ed1b0f58283ecc029fac23ecc029f95b3ec6503e1d53ec6503e06f3ec099cb2583ec099cb0f33ebadf40f133ebadf40daf3eb52099a063eb520998a33eaf5dcf4653eaf5dcf3033ea996dbe983ea996dbd373ea3cbb98363ea3cbb96d63e9dfc620043e9dfc61ea53e9828cf3f33e9828cf2953e9250fb11e3e9250fafc13e8c74df3c53e8c74df2693e86947574d3e8694755f23e80afb763d3e80afb74e33e7ac69ea3b3e7ac69e8e23e74d924c093e74d924ab13e6ee7433833e6ee74322c3e68f0f379c3e68f0f36463e62f62ee5c3e62f62ed073e5cf6eecdc3e5cf6eeb883e56f32c7443e56f32c5f13e50eae10c93e50eae0f773e4ade05ba83e4ade05a573e44cc939243e44cc937d43e3eb6839853e3eb6838363e389bcec123e389bceac43e327c6df0f3e327c6ddc23e2c5859fba3e2c5859e6e3e262f8ba493e262f8b8fe3e2001fb9e63e2001fb89c3e19cfa28a93e19cfa27603e139878f9a3e139878e523e0d5c776a93e0d5c775623e071b964ae3e071b963683e00d5cdf633e00d5cde1e3dfa8b16b613dfa8b16a1d3df43b68c1e3df43b68adb3dede6bc3e83dede6bc2a63de78d093e13de78d092a03de12e47bfd3de12e47abd3ddaca6fafd3ddaca6f9be3dd46178e6b3dd46178d2d3dcdf35b2963dcdf35b1593dc7800e28f3dc7800e1533dc107898253dc107896ea3dba89c4bdf3dba89c4aa53db406b74fa3db406b73c13dad7e589643dad7e5882c3da6f09fdb73da6f09fc803da05d845363da05d844003d99c4fd1c83d99c4fd0933d9327013f33d9327012bf3d8c8387ad83d8c83879a53d85da8742e3d85da872fc3d7f2bf6c3e3d7f2bf6b0d3d7877ccddd3d7877cccad3d71be002683d71be001393d6afe871bf3d6afe870913d64395823f3d6439581123d5d6e698bf3d5d6e697933d569db18883d569db175d3d4fc7263523d4fc7262283d48eabd93e3d48eabd8153d42086d8cf3d42086d7a73d3b202bee83d3b202bdc13d3431ee6c13d3431ee59b3d2d3daa9e73d2d3daa8c23d2643560323d264355f0e3d1f42e5fc13d1f42e5e9e3d183c4fcf43d183c4fbd23d112f88a643d112f889433d0a1c858de3d0a1c857be3d03033b75e3d03033b63f3cfbe39f3063cfbe39f1e83cf4bda57193cf4bda55fc3ced9142cf43ced9142bd83ce65e6bc063ce65e6baeb3cdf25149cb3cdf25148b13cd7e5319c33cd7e5318aa3cd09eb6d6d3cd09eb6c553cc9519843d3cc951983263cc1fdc9b983cc1fdc9a823cbaa33eec83cbaa33edb33cb341eb6f73cb341eb5e33cabd9c2b283cabd9c2a153ca46ab802e3ca46ab7f1c3c9cf4be8a13c9cf4be7903c9577c94db3c9577c93cb3c8df3cb2ea3c8df3cb1db3c8668b6e8d3c8668b6d7f3c7ed67f1273c7ed67f01a3c773d161b73c773d160ab3c6f9c6e4d03c6f9c6e3c53c67f479c8e3c67f479b843c60452a88f3c60452a7863c588e725e83c588e724e03c50d042f193c50d042e123c490a8dc073c490a8db013c413d441f03c413d440eb3c3968573603c39685725c3c318bb80263c318bb7f233c29a75754b3c29a7574493c21bb25d073c21bb25c063c19c713eb43c19c713db43c11cb11ec33c11cb11dc43c09c70feb23c09c70fdb43c01bafdcff3c01bafdc023bf9a6cb51b3bf9a6cb41f3bf18a67f5e3bf18a67e633be965c30fd3be965c30033be138cbbf93be138cbb003bd90370f153bd90370e1d3bd0c5a15c73bd0c5a14d03bc87f4b82b3bc87f4b7353bc0305daf53bc0305da003bb7d8c5f633bb7d8c5e6f3baf787232e3baf787223b3ba70f5007c3ba70f4ff8a3b9e9d4cdcf3b9e9d4ccde3b962255df93b962255d093b8d9e580083b8d9e57f193b85113ff3a3b85113fe4c3b7c7afa2ea3b7c7afa1fd3b73db72e803b73db72d943b6b32961603b6b32960753b62804f6d83b62804f5ee3b59c48a60f3b59c48a5263b50ff321f23b50ff3210a3b4830319223b48303183b3b3f57735e23b3f57734fc3b3674e1e013b3674e1d1c3b2d88672c73b2d88671e33b2491ed0e33b2491ed0003b1b915d0523b1b915cf703b1286a044f3b1286a036e3b09719fb393b09719fa593b005243e803b005243da13af7287528b3af728751ad3aedf41b6a43aedf41b5c73ae4b51e4de3ae4b51e4023adb6b652003adb6b651253ad216d6d683ad216d6c8e3ac8b75a0f53ac8b75a01c3abf4cd50eb3abf4cd50133ab5d72dbdb3ab5d72db043aac5649a843aac56499ae3aa2ca0dfbc3aa2ca0dee73a99325f8503a99325f77c3a8f8f22ae83a8f8f22a153a85e03b7eb3a85e03b7193a7c258d95c3a7c258d88b3a725efc2c03a725efc1f03a688c6a0fc3a688c6a02d3a5eadb9a323a5eadb99643a54c2ccda43a54c2cccd73a4acb8538e3a4acb852c23a40c7c3d053a40c7c3c3a3a36b7693d23a36b7693083a2c9a55a4c3a2c9a559833a227068b353a227068a6d3a1839819923a1839818cb3a0df57f0813a0df57efbb3a03a43f3153a03a43f25039f9459fc2739f9459fb6339eed97de3039eed97dd6d39e45fb631939e45fb625739d9d824c1039d9d824b4f39cf42a515a39cf42a509a39c49f1222439c49f1216539b9ed4645039b9ed4639239af2d1b44539af2d1b38839a45e6a4bb39a45e6a3ff3999810be883999810bdcd398e94d8068398e94d7fae398399a5ec6398399a5e0d39788f4c38439788f4c2cc396d75a0dbf396d75a0d0839624c7919539624c790df395713a97e4395713a972f394bcb05e0f394bcb05d5b394072615b9394072615063935098e4843935098e3d23929905e3cc3929905e31b391e06a205f391e06a1faf39126c29a3439126c299853906c0c44233906c0c437538fb044039638fb04402e938ef366b03838ef366af8c38e357113a638e357112fb38d765fe91b38d765fe87138cb62fdd1738cb62fdc6e38bf4dd8d0a38bf4dd8c6238b326586f638b3265864f38a6ec4490f38a6ec44869389a9f6415e389a9f640b9388e3f7cd5a388e3f7ccb63881cc539823881cc538df387545ac0f1387545ac04f3868ab48cf43868ab48c53385bfceb494385bfceb3f4384f3a53c27384f3a53b88384263414d43842634143638357771c1838357771b7b382876a1b47382876a1aab381b608c708381b608c66d380e34ebecc380e34ebe323800f378c423800f378ba937f39bea2c537f39bea22d37e62df5ec837e62df5e3137d8a95053937d8a9504a337cb0dac2e237cb0dac24d37bd5ababc437bd5abab3037af902ba6b37af902b9d837a1adacf3e37a1adaceac3793b2eafc93793b2eaf3837859f905ff37859f9056f37777345f7637777345ee737692db2c9e37692db2c10375ace7bfed375ace7bf60374c5544d0a374c5544c7e373dc1ae7ea373dc1ae75f372f13583e6372f135835c372049df2cd372049df244371164de3e7371164de35f370263ee2f6370263ee26f36f346a572736f346a56a136e40c981fa36e40c9817536d4b557e2436d4b557da036c54073e6136c54073dde36b5ad78c3f36b5ad78bbd36a5fbf06d936a5fbf065836962b6218836962b6210836863b5228736863b5220836762b4218536762b421073665fab06333665fab05b63655a9186b53655a918639364535f2610364535f25953634a0b327f3634a0b32053623e8cc3bc3623e8cc34336130dab93336130dab8bb36020ebb82336020ebb7ac35f0eb629ad35f0eb6293735dfa3038cc35dfa30385735ce34fd03735ce34fcfc335bca0a982e35bca0a97bb35aae55f42935aae55f3b735990270075359902700043586f728fae3586f728f3e3574c2d28243574c2d27b5356264b011b356264b00ad354fdbffff2354fdbfff85353d27fb521353d27fb4b5352a47d591c352a47d58b135173abc90835173abc89e3503ffd83523503ffd82e934f0964a41434f0964a3ac34dcfd2e15234dcfd2e0eb34c9339870a34c933986a434b5389730e34b538972a934a10b310b034a10b3104c348caa65430348caa653cd3478152b5f43478152b59234634a72d8134634a72d20344e4922c30344e4922bd0343910197a03439101974134239e2c3da34239e2c37c340df226d29340df226ccc33f80acb19b33f80acb13f33e1e6d0a2a33e1e6d09cf33cb84e438433cb84e432a33b4e3a766e33b4e3a7615339e01affb9339e01aff613386dd877c43386dd8776d336f75aa980336f75aa92a3357c8888f13357c88889c333fd482920333fd4828cc332797eb174332797eb121330f1105269330f110521732f63e0399532f63e0394432dd1d084f732dd1d084a732c3ac2357632c3ac2352732a9e95208732a9e952039328fd27e0ef328fd27e0a23275657c6813275657c635325aa00c4d4325aa00c489323f7fd60cd323f7fd608332240269cef32240269ca63208253e4553208253e40d31ebe5af43831ebe5af3f131cf40fc3e231cf40fc39c31b23446aeb31b23446aa63194bc9059f3194bc9055b3176d6b975f3176d6b971c31587f7eace31587f7ea8c3139b376f9d3139b376f5c311a6f115b8311a6f1157830faae9259830faae9255930da6e1157730da6e1153930b9a975b1830b9a975adb30985c739ca30985c7398e30768288c4d30768288c12305416f8a26305416f89ec303114c87f5303114c87bc300d76bb240300d76bb2082fe9374c21b2fe9374c1e42fc450aab0a2fc450aaad42f9ebcb41592f9ebcb41242f7874ed8132f7874ed7df2f51727d5a22f51727d56f2f29ae23e052f29ae23dd32f0120331582f0120331272ed7c085d4d2ed7c085d1d2ead8675ff02ead8675fc12e8268d19df2e8268d19b12e565dcedd32e565dceda62e295afeb022e295afead62dfb553df802dfb553df552dcc40a4f502dcc40a4f262d9c1074c4c2d9c1074c232d6ab702a5e2d6ab702a362d3825a0ac32d3825a0a9c2d044c838202d044c837fa2ccf1aa4c122ccf1aa4bed2c987da15742c987da15502c6061935032c6061934e02c26b0e63e22c26b0e63c02beb542550a2beb54254e92bae31c1f8b2bae31c1f6b2b6f2dd1b9a2b6f2dd1b7b2b2e29c17892b2e29c176b2aeb03fc3992aeb03fc37c2aa59782bbb2aa59782b9f2a5dbb70c4a2a5dbb70c2f2a13426c1d02a13426c1b629c5f9f830529c5f9f82ec2975a9a7dff2975a9a7de7292212254332922122541c28caec0494e28caec04938286fe65439d286fe6543882810a4d733d2810a4d732927acbdd0f5527acbdd0f422743b7408c42743b7408b226d5035c39326d5035c382265ffc0bc42265ffc0bc3225e3dd0402225e3dd04013255fbbfbc00255fbbfbbf224d27e30b7224d27e30b65243aca0aca1243aca0ac952396f3008c92396f3008be22e4dcbdc4322e4dcbdc392221d08d0122221d08d009214a3c571c1214a3c571b920594b662b120594b662aa1f483a5519f1f483a551991e0d26a3ded1e0d26a3de81c98c98c98f1c98c98c98b1ad1ad1ad1d1ad1ad1ad1a1888888888a18888888888155555555561555555555510000000000100000000000000000000000000000000
def basis (j : ℕ) : Box :=
  ⟨((harmonicCode >>> (88*j)) % 2^44:ℕ),((harmonicCode >>> (88*j+44)) % 2^44:ℕ)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem basis_next : ∀ i : Fin 1024,
    basis (i.val+1) = (basis i.val).plus (.round ((2*(i.val:ℚ)+1)⁻¹)) := by decide +kernel

theorem basis_fits (r : ℕ) (hr : r≤1024) : (basis r).Fits (G (2*r)) := by
  induction r with
  | zero =>
    have h : basis 0=.zero := by decide +kernel
    simpa [h,G] using Box.zero_fits
  | succ r ih =>
    rw [basis_next ⟨r,by omega⟩]
    have ho : Odd (2*r+1) := ⟨r,rfl⟩
    have he : ¬ Odd (2*r+1+1) := by rw [Nat.odd_iff];omega
    rw [show 2*(r+1)=2*r+1+1 by omega,G_succ,G_succ]
    simp only [oddInv,if_pos ho,if_neg he,add_zero]
    apply Box.plus_fits (ih (by omega))
    simpa using (Box.round_fits ((2*(r:ℚ)+1)⁻¹))

def lookupG := compactG basis

theorem lookupG_fits (n : ℕ) : (lookupG n).Fits (G n) := compactG_fits basis basis_fits n

end OddMobius

namespace OddMobius
noncomputable section
open Finset Real

def coeffWeight (Y : ℕ) := ∑ d ∈ Icc 1 (Y+1), |truncated Y d| *(d:ℝ)

theorem large_model (Y x M : ℕ) (hx : 31*(Y+1) ≤ x) (hM : x ≤ M) :
    |model Y x - model Y M| ≤
      (54/100:ℝ)*coeffWeight Y/x + (54/100:ℝ)*coeffWeight Y/M := by
  let shift := (log (x:ℝ)-log (M:ℝ))/2
  have hz : (∑ d ∈ Icc 1 (Y+1),truncated Y d) = 0 := truncate_large Y _ (Nat.lt_succ_self _)
  have eq : model Y x-model Y M =
      ∑ d ∈ Icc 1 (Y+1),truncated Y d*(G (x/d)-G (M/d)-shift) := by
    simp only [model,mul_sub,sum_sub_distrib,← sum_mul,hz,zero_mul,sub_zero]
  rw [eq]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ d ∈ Icc 1 (Y+1), |truncated Y d| *((54/100:ℝ)*d/x+(54/100:ℝ)*d/M) := by
      apply sum_le_sum
      intro d hd
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact entry_difference (mem_Icc.mp hd).1 ((Nat.mul_le_mul_left 31 (mem_Icc.mp hd).2).trans hx) hM
    _ = _ := by
      unfold coeffWeight
      simp only [mul_sum,sum_div]
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro _ _; ring

end
end OddMobius

namespace OddMobius.Table
open Finset

def dots (rows : List Term) (x : ℕ) : Box :=
  let dot := fun (t : Term) => t.2.term (lookupG (x/t.1)) (lookupG (x/t.1))
  ⟨(rows.map (fun t => (dot t).low)).sum,(rows.map (fun t => (dot t).high)).sum⟩

theorem dots_fits (Y x : ℕ) : (dots (all Y) x).Fits2 (model Y x) := by
  have he : dots (all Y) x=sumCell Y x x (coefs Y) lookupG := by
    have extBox {a b : Box} (l : a.low=b.low) (h : a.high=b.high) : a=b := by
      cases a; cases b; simp_all
    apply extBox
    · exact all_sum (fun d b => (b.term (lookupG (x/d)) (lookupG (x/d))).low) (by
        intro d; simp [Box.zero,Box.term]) Y
    · exact all_sum (fun d b => (b.term (lookupG (x/d)) (lookupG (x/d))).high) (by
        intro d; simp [Box.zero,Box.term]) Y
  rw [he]
  exact sumCell_fits Y x x x le_rfl le_rfl _ _ (coefs_fits Y) lookupG_fits

def weight (rows : List Term) := (rows.map fun (t:Term) =>
      max (-t.2.low) t.2.high * (t.1:ℤ)).sum
theorem weight_upper (Y : ℕ) : coeffWeight Y * Q ≤ (weight (all Y):ℝ) := by
  let fn := fun (d:ℕ) (b:Box) => max (-b.low) b.high * (d:ℤ)
  have he := all_sum fn (by intro d; simp [fn,Box.zero]) Y
  change _ ≤ (((List.map (fun t : Term => fn t.1 t.2) (all Y)).sum:ℤ):ℝ)
  rw [he]
  simp only [coeffWeight,sum_mul,Int.cast_sum]
  apply sum_le_sum
  intro i hi
  obtain ⟨ll,uu⟩ := coefs_fits Y i hi
  have h : |truncated Y i| * Q ≤ max (-(coefs Y i).low:ℤ) (coefs Y i).high := by
    rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) Q),← abs_mul]
    push_cast
    apply abs_le.mpr
    exact ⟨by linarith [le_max_left (-(coefs Y i).low:ℝ) ((coefs Y i).high:ℝ)],
      uu.trans (le_max_right _ _)⟩
  simp only [fn,Int.cast_mul,Int.cast_natCast]
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)

noncomputable def roundedModel (rows : List Term) (n : ℕ) : ℝ :=
  (rows.map fun (t:Term) => (t.2.low:ℝ)*G (n/t.1)).sum

def spread (rows : List Term) : ℤ := (rows.map fun (t:Term) => t.2.high - t.2.low).sum

theorem model_rounding (Y n : ℕ) {M : ℝ} (hG : G n ≤ M) :
    0 ≤ model Y n *Q - roundedModel (all Y) n ∧
      model Y n *Q - roundedModel (all Y) n ≤ spread (all Y)*M := by
  let φ := fun (d:ℕ) (b:Box) => (b.low:ℝ)*G (n/d)
  have hea := all_sum φ (by intro d; simp [φ,Box.zero]) Y
  have he : roundedModel (all Y) n = _ := hea
  let e := fun d => truncated Y d*Q-(coefs Y d).low
  have hdiff : model Y n*Q - roundedModel (all Y) n =
        ∑ d ∈ Icc 1 (Y+1), e d * G (n/d) := by
    rw [he,model,sum_mul,← sum_sub_distrib]
    apply sum_congr rfl
    intro d _; dsimp [φ,e]; ring
  rw [hdiff]
  let diff := fun (_:ℕ) (b:Box) => b.high-b.low
  have hsp : spread (all Y) = _ := all_sum diff (fun _ => sub_self _) Y
  rw [hsp,Int.cast_sum,sum_mul]
  constructor
  · apply sum_nonneg
    intro i hi; exact mul_nonneg (sub_nonneg.mpr (coefs_fits Y i hi).1) (G_nonneg _)
  · apply sum_le_sum
    intro i hi
    obtain ⟨hl,hu⟩ := coefs_fits Y i hi
    simp only [diff,Int.cast_sub]
    exact mul_le_mul (sub_le_sub_right hu _) ((G_mono (Nat.div_le_self n i)).trans hG)
      (G_nonneg _) (sub_nonneg.mpr (hl.trans hu))
end OddMobius.Table

namespace OddMobius.Table
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem exact_weight : weight certified = 4520292353681717 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem exact_spread : spread certified = 6616 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem max_harmonic : (lookupG 536870912).high ≤ 16*(Q:ℤ) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem dot8192 : dots certified 8192 = ⟨797955558494319921136649,797955719102594390748855⟩ := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem dot16384 : dots certified 16384 = ⟨799898567481969639709760,799898798433863919030217⟩ := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem dot32768 : dots certified 32768 = ⟨797494436827287519913294,797494732404222639857272⟩ := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem dot65536 : dots certified 65536 = ⟨797798353442418166306835,797798697986385908528800⟩ := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem dot131072 : dots certified 131072 = ⟨798012048568947411297502,798012450602301019570476⟩ := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem dot262144 : dots certified 262144 = ⟨798011172943461503859004,798011632444633513026527⟩ := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem dot536870912 : dots certified 536870912 = ⟨798064968114331015086149,798065799992673581690990⟩ := by decide +kernel
theorem weight8192 : coeffWeight 8192 ≤ 4112 := by
  have hh:=weight_upper 8192
  rw [certified_eq,exact_weight] at hh
  norm_num only [Q, Nat.cast_ofNat,Int.cast_ofNat] at hh
  linarith

theorem small_G {n : ℕ} (h : n ≤ 536870912) : G n ≤ 16 := by
  have x := (lookupG_fits 536870912).2
  have y : ((lookupG 536870912).high:ℝ) ≤ (16:ℝ)*Q := by exact_mod_cast max_harmonic
  have hq : (0:ℝ)<Q := by norm_num [Q]
  exact (G_mono h).trans ((mul_le_mul_iff_left₀ hq).mp (x.trans y))

theorem rounding8192 {n : ℕ} (h : n ≤ 536870912) :
    0 ≤ model 8192 n * Q - roundedModel certified n ∧
    model 8192 n * Q - roundedModel certified n ≤ 105856 := by
  have a:=model_rounding 8192 n (small_G h)
  rw [certified_eq,exact_spread] at a
  exact_mod_cast a
end OddMobius.Table

namespace OddMobius
open Finset

noncomputable def absPartial (x : ℕ) : ℝ := ∑ n ∈ Icc 1 x, |h n|

structure MassBox where
  signed : Box
  absLow : ℤ
deriving Inhabited

def MassBox.Fits (m : MassBox) (s a : ℝ) := m.signed.Fits s ∧ (m.absLow:ℝ) ≤ a*Q
def MassBox.plus (l r : MassBox) : MassBox := ⟨l.signed.plus r.signed, l.absLow+r.absLow⟩
def rowMass (k : ℕ) : MassBox :=
  let z := (row k).2
  ⟨.round z,(Box.round |z|).low⟩
def massWalk : ℕ → ℕ → MassBox → MassBox
  | 0, _, m => m
  | n+1, start, m => massWalk n (start+1) (m.plus (rowMass (start+1)))

theorem massWalk_fits (n start : ℕ) (m : MassBox)
    (hm : m.Fits (partialSum h start) (absPartial start)) :
    (massWalk n start m).Fits (partialSum h (start+n)) (absPartial (start+n)) := by
  induction n generalizing start m with
  | zero => simpa [massWalk] using hm
  | succ n ih =>
    rw [massWalk,show start+(n+1)=start+1+n by omega]
    apply ih
    have hh := (arithRow_spec (start+1+1) (start+1) (Nat.lt_succ_self _)).2
    change (((row (start+1)).2:ℚ):ℝ)=_ at hh
    have hs := Box.round_fits (row (start+1)).2
    have ha := (Box.round_fits |(row (start+1)).2|).1
    rw [hh] at hs
    rw [Rat.cast_abs,hh] at ha
    obtain ⟨hl,hu⟩ := hm
    unfold partialSum absPartial
    rw [sum_Icc_succ_top (by omega),sum_Icc_succ_top (by omega)]
    refine ⟨Box.plus_fits hl hs,?_⟩
    change ((m.absLow+(Box.round |(row (start+1)).2|).low:ℤ):ℝ) ≤ _
    simp only [Int.cast_add,add_mul]
    exact add_le_add hu ha

def prodStep (p : ℕ) (u : ℤ) : ℤ :=
  if p.Prime ∧ p≠2 then u + ⌈(u:ℚ)/((p:ℚ)-1)^2⌉ else u
def prodWalk : ℕ → ℕ → ℤ → ℤ
  | 0, _, u => u
  | n+1,k,u => prodWalk n (k+1) (prodStep (k+1) u)

theorem prodWalk_upper (n k : ℕ) (u : ℤ) (hu : finiteProduct k*Q ≤ (u:ℝ)) :
    finiteProduct (k+n)*Q ≤ (prodWalk n k u:ℝ) := by
  induction n generalizing k u with
  | zero => simpa [prodWalk] using hu
  | succ n ih =>
    rw [prodWalk,show k+(n+1)=k+1+n by omega]
    apply ih
    have he : finiteProduct (k+1) = finiteProduct k * localFactor (k+1) := prod_range_succ _ _
    rw [he,mul_right_comm]
    apply (mul_le_mul_of_nonneg_right hu (zero_le_one.trans (factor_one_le _))).trans
    by_cases hp : (k+1).Prime ∧ k+1≠2
    · simp only [localFactor,prodStep,if_pos hp,Int.cast_add,mul_add,mul_one]
      gcongr
      have hceil := Int.le_ceil ((u:ℚ)/((k+1:ℕ)-1:ℚ)^2)
      push_cast at *
      rw [mul_one_div]
      exact_mod_cast hceil
    · simp only [localFactor,prodStep,if_neg hp,mul_one,le_refl]

end OddMobius

namespace OddMobius
deriving instance DecidableEq for MassBox

def prodFastStep (p : ℕ) (u : ℤ) : ℤ :=
  if (2 ≤ p ∧ p.minFac=p) ∧ p≠2 then u + ⌈(u:ℚ)/((p:ℚ)-1)^2⌉ else u
def prodFast : ℕ → ℕ → ℤ → ℤ
  | 0, _, u => u
  | n+1,k,u => prodFast n (k+1) (prodFastStep (k+1) u)
theorem prodFast_eq (n k : ℕ) (u : ℤ) : prodFast n k u=prodWalk n k u := by
  induction n generalizing k u with
  | zero => rfl
  | succ n ih => simp only [prodFast,prodWalk,ih,prodFastStep,prodStep,Nat.prime_def_minFac]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem MC0 : massWalk 1024 0 ⟨⟨0,0⟩,0⟩ = ⟨⟨724986508934,724986509445⟩,1549758740206⟩ := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PC0 : prodWalk 1024 0 1099511627776 = 1553649345839 := by rw [← prodFast_eq]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem MC1024 : massWalk 1024 1024 ⟨⟨724986508934,724986509445⟩,1549758740206⟩ = ⟨⟨725878626449,725878627472⟩,1551399654500⟩ := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PC1024 : prodWalk 1024 1024 1553649345839 = 1553752455196 := by rw [← prodFast_eq]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem MC2048 : massWalk 1024 2048 ⟨⟨725878626449,725878627472⟩,1551399654500⟩ = ⟨⟨725569718824,725569720359⟩,1552130692357⟩ := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PC2048 : prodWalk 1024 2048 1553752455196 = 1553784735904 := by rw [← prodFast_eq]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem MC3072 : massWalk 1024 3072 ⟨⟨725569718824,725569720359⟩,1552130692357⟩ = ⟨⟨725679881733,725679883780⟩,1552548481752⟩ := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PC3072 : prodWalk 1024 3072 1553784735904 = 1553800100040 := by rw [← prodFast_eq]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem MC4096 : massWalk 1024 4096 ⟨⟨725679881733,725679883780⟩,1552548481752⟩ = ⟨⟨725727246751,725727249310⟩,1552732126225⟩ := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PC4096 : prodWalk 1024 4096 1553800100040 = 1553809026211 := by rw [← prodFast_eq]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem MC5120 : massWalk 1024 5120 ⟨⟨725727246751,725727249310⟩,1552732126225⟩ = ⟨⟨725788956124,725788959195⟩,1552865767233⟩ := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PC5120 : prodWalk 1024 5120 1553809026211 = 1553814725722 := by rw [← prodFast_eq]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem MC6144 : massWalk 1024 6144 ⟨⟨725788956124,725788959195⟩,1552865767233⟩ = ⟨⟨725709632454,725709636037⟩,1553028316197⟩ := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PC6144 : prodWalk 1024 6144 1553814725722 = 1553818792643 := by rw [← prodFast_eq]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem MC7168 : massWalk 1024 7168 ⟨⟨725709632454,725709636037⟩,1553028316197⟩ = ⟨⟨725736417528,725736421623⟩,1553100652503⟩ := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PC7168 : prodWalk 1024 7168 1553818792643 = 1553821758398 := by rw [← prodFast_eq]; decide +kernel
theorem mass8192 : (⟨⟨725736417528,725736421623⟩,1553100652503⟩ : MassBox).Fits (partialSum h 8192) (absPartial 8192) := by
  have h0 : (⟨⟨0,0⟩,0⟩ : MassBox).Fits (partialSum h 0) (absPartial 0) := by norm_num [MassBox.Fits,Box.Fits,partialSum,absPartial]
  have h1024 := massWalk_fits 1024 0 _ h0
  rw [MC0] at h1024
  have h2048 := massWalk_fits 1024 1024 _ h1024
  rw [MC1024] at h2048
  have h3072 := massWalk_fits 1024 2048 _ h2048
  rw [MC2048] at h3072
  have h4096 := massWalk_fits 1024 3072 _ h3072
  rw [MC3072] at h4096
  have h5120 := massWalk_fits 1024 4096 _ h4096
  rw [MC4096] at h5120
  have h6144 := massWalk_fits 1024 5120 _ h5120
  rw [MC5120] at h6144
  have h7168 := massWalk_fits 1024 6144 _ h6144
  rw [MC6144] at h7168
  have h8192 := massWalk_fits 1024 7168 _ h7168
  rw [MC7168] at h8192
  exact h8192
theorem cap8192 : finiteProduct 8192*Q ≤ (1553821758398:ℝ) := by
  have p0 : finiteProduct 0*Q ≤ (1099511627776:ℤ) := by norm_num [finiteProduct,localFactor,Q]
  have p1024 := prodWalk_upper 1024 0 _ p0
  rw [PC0] at p1024
  have p2048 := prodWalk_upper 1024 1024 _ p1024
  rw [PC1024] at p2048
  have p3072 := prodWalk_upper 1024 2048 _ p2048
  rw [PC2048] at p3072
  have p4096 := prodWalk_upper 1024 3072 _ p3072
  rw [PC3072] at p4096
  have p5120 := prodWalk_upper 1024 4096 _ p4096
  rw [PC4096] at p5120
  have p6144 := prodWalk_upper 1024 5120 _ p5120
  rw [PC5120] at p6144
  have p7168 := prodWalk_upper 1024 6144 _ p6144
  rw [PC6144] at p7168
  have p8192 := prodWalk_upper 1024 7168 _ p7168
  rw [PC7168] at p8192
  exact p8192
theorem uniform_H {x : ℕ} (hx : 8192 ≤ x) : (⟨724825612968,726647226183⟩ : Box).Fits (partialSum h x) := by
  obtain ⟨⟨l,h⟩,a⟩ := mass8192
  have c := cap8192
  have b := abs_le.mp (anchored (P:=8192) (by decide) hx)
  unfold absPartial at a
  norm_num [Box.Fits,Q] at l h a c b ⊢
  constructor <;> linarith [b.1,b.2]
end OddMobius

namespace OddMobius
open Finset
def micros : ℕ → ℕ
  | 0 => 5904
  | 1 => 3931
  | 2 => 2006
  | 3 => 1538
  | 4 => 1306
  | 5 => 1147
  | 6 => 5161
  | 7 => 3044
  | 8 => 1985
  | 9 => 1456
  | 10 => 1191
  | 11 => 1058
  | 12 => 992
  | 13 => 959
  | 14 => 943
  | 15 => 934
  | _ => 0

noncomputable def bandLimit (i : ℕ) : ℝ := (micros i:ℝ)/1000000

theorem far_center (x : ℕ) (hy : 8192 ≤ x) :
    |partialSum h x - model 8192 536870912| ≤ 920/1000000 := by
  obtain ⟨a,b⟩ := uniform_H hy
  have hc := Table.dots_fits 8192 536870912
  rw [Table.certified_eq,Table.dot536870912] at hc
  obtain ⟨l,u⟩ := hc
  change (724825612968:ℝ) ≤ partialSum h x * 1099511627776 at a
  change partialSum h x * 1099511627776 ≤ (726647226183:ℝ) at b
  change (798064968114331015086149:ℝ) ≤ model 8192 536870912 * 1099511627776^2 at l
  change model 8192 536870912 * 1099511627776^2 ≤ (798065799992673581690990:ℝ) at u
  rw [abs_le]
  constructor <;> linarith only [a,b,l,u]

theorem far_cost (i : Fin 16) : 6 ≤ i.val →
    (920/1000000:ℝ)+(54/100:ℝ)*4112/(8192*2^i.val)+(54/100:ℝ)*4112/536870912
      ≤ (micros i.val:ℝ)/1000000 := by
  fin_cases i <;> norm_num [micros]

theorem far_band (i x : ℕ) (hi : i < 16) (hh : 6 ≤ i) (hl : 8192*2^i ≤ x) (hu : x ≤ 536870912) :
    |residual 8192 x| ≤ bandLimit i := by
  have hp : 2^6 ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by decide) hh
  have hL := Nat.mul_le_mul_left 8192 hp
  have hx : 31*(8192+1) ≤ x := by omega
  have hv := large_model 8192 x 536870912 hx hu
  have hfreq : (8192:ℝ)*2^i ≤ x := by exact_mod_cast hl
  have hcost := far_cost ⟨i,hi⟩ hh
  have hc : (920/1000000:ℝ)+(54/100:ℝ)*4112/(8192*2^i)+(54/100:ℝ)*4112/536870912 ≤ bandLimit i := by
    unfold bandLimit
    exact hcost
  have div1 : (54/100:ℝ)*coeffWeight 8192/x ≤ (54/100:ℝ)*4112/(8192*2^i) := by
    apply div_le_div₀ _ _ (by positivity) hfreq
    · positivity
    · gcongr; exact Table.weight8192
  have div2 : (54/100:ℝ)*coeffWeight 8192/536870912 ≤ (54/100:ℝ)*4112/536870912 := by
    gcongr; exact Table.weight8192
  have t := abs_sub_le (partialSum h x) (model 8192 536870912) (model 8192 x)
  rw [abs_sub_comm (model 8192 536870912)] at t
  exact t.trans (by linarith only [far_center x (by omega),hv,div1,div2,hc])

end OddMobius

namespace OddMobius.Packed
open Finset

def rep : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | fuel+1,stride,count =>
    if count ≤ 1 then count else
    let half := count/2
    let w := rep fuel stride half
    let both := w + (w <<< (stride*half))
    if count%2=1 then both+(1 <<< (stride*(count-1))) else both

theorem rep_eq (fuel stride count : ℕ) (h : count < 2^fuel) :
    rep fuel stride count = ∑ i ∈ range count, (2:ℕ)^(stride*i) := by
  induction fuel generalizing count with
  | zero =>
    have hh : count = 0 := by simpa using h
    subst count
    simp [rep]
  | succ f ih =>
    rw [rep]
    by_cases hc : count ≤ 1
    · rw [if_pos hc]
      interval_cases count <;> simp
    · rw [if_neg hc]
      let m := count/2
      have hm : m < 2^f := by dsimp [m]; rw [pow_succ] at h; omega
      have even : (∑ i ∈ range (m+m),(2:ℕ)^(stride*i)) =
          rep f stride m + (rep f stride m <<< (stride*m)) := by
        rw [ih _ hm,Nat.shiftLeft_eq,sum_range_add]
        congr 1
        rw [sum_mul]
        apply sum_congr rfl
        intro j _
        rw [Nat.mul_add,pow_add,mul_comm]
      dsimp only
      by_cases hc' : count%2=1
      · rw [if_pos hc']
        have he : count=m+m+1 := by dsimp [m]; omega
        have hd : count-1=m+m := by omega
        conv_rhs => rw [he,sum_range_succ,even]
        simp only [hd,Nat.shiftLeft_eq,one_mul]
        rfl
      · rw [if_neg hc']
        have he : count=m+m := by dsimp [m];omega
        conv_rhs => rw [he,even]
end OddMobius.Packed

namespace OddMobius.Packed
open Finset

def phase (m d : ℕ) := (d+(d-1)/2-m%d)%d

theorem phase_iff (m d i : ℕ) (hd : 0<d) (ho : Odd d) :
    d ∣ 2*(m+i)+1 ↔ i%d=phase m d := by
  let a := (d-1)/2
  have ha : 2*a+1=d := by dsimp [a]; rw [Nat.odd_iff] at ho; omega
  have hv := Nat.mod_lt m hd
  have hj : m+phase m d ≡ a [MOD d] := calc
    m+phase m d ≡ m%d+(d+a-m%d) [MOD d] :=
        (Nat.mod_modEq m d).symm.add (Nat.mod_modEq _ _)
    _ = d+a := by omega
    _ ≡ a [MOD d] := by simp [Nat.ModEq]
  have d0 : 2*a+1 ≡ 0 [MOD d] := ha ▸ Nat.modulus_modEq_zero
  have cp : d.gcd 2=1 := Nat.coprime_two_right.mpr ho
  have hx : i ≡ phase m d [MOD d] ↔ i%d=phase m d := by
    change _ = (phase m d)%d ↔ _
    rw [Nat.mod_eq_of_lt (show phase m d < d from Nat.mod_lt _ hd)]
  rw [← hx,← Nat.modEq_zero_iff_dvd]
  constructor
  · intro h
    have hh := (Nat.ModEq.add_iff_right (Nat.ModEq.refl 1)).mp (h.trans d0.symm)
    exact Nat.ModEq.add_left_cancel' m ((Nat.ModEq.cancel_left_of_coprime cp hh).trans hj.symm)
  · intro h
    exact (((h.add_left m).trans hj).mul_left 2 |>.add_right 1).trans d0

def strideWord (m d slots : ℕ) : ℕ :=
  let j := phase m d
  if slots ≤ j then 0 else
  let count := (slots-1-j)/d+1
  rep 20 (80*d) count <<< (80*j)

theorem phase_set (slots d j : ℕ) (hd : 0<d) (hj : j<d) (hjs : j<slots) :
    (range slots).filter (fun i => i%d=j) =
    (range ((slots-1-j)/d+1)).image (fun k => j+d*k) := by
  ext i
  simp only [mem_filter, mem_range, mem_image]
  constructor
  · rintro ⟨hs,hi⟩
    have he := Nat.mod_add_div i d
    rw [hi] at he
    refine ⟨i/d,?_,he⟩
    apply Nat.lt_succ_of_le
    apply (Nat.le_div_iff_mul_le hd).mpr
    rw [Nat.mul_comm]
    omega
  · rintro ⟨k,hk,rfl⟩
    have hle := (Nat.le_div_iff_mul_le hd).mp (Nat.le_of_lt_succ hk)
    rw [Nat.mul_comm] at hle
    exact ⟨by omega,by simp [Nat.mod_eq_of_lt hj]⟩

theorem stride_eq (m d slots : ℕ) (hd : 0<d) (ho : Odd d) (cap : slots<2^20) :
    strideWord m d slots = ∑ i ∈ range slots,
      if d ∣ 2*(m+i)+1 then (2:ℕ)^(80*i) else 0 := by
  simp_rw [phase_iff m d _ hd ho]
  rw [← sum_filter]
  let j := phase m d
  have hj : j<d := Nat.mod_lt _ hd
  by_cases he : slots ≤ j
  · have empty : (range slots).filter (fun i => i%d=j) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hh,hi⟩ := mem_filter.mp hi
      have hs := mem_range.mp hh
      have hm := Nat.mod_le i d
      omega
    simp only [strideWord,j,if_pos he,empty,sum_empty]
  · have hjs : j<slots := by omega
    let count := (slots-1-j)/d+1
    have hcap : count<2^20 := by have h:=Nat.div_le_self (slots-1-j) d; dsimp [count]; omega
    rw [phase_set slots d j hd hj hjs,sum_image (by
      intro a _ b _ h
      exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel h))]
    change (if slots≤j then 0 else _) = _
    rw [if_neg he,Nat.shiftLeft_eq,rep_eq 20 (80*d) count hcap,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [← pow_add]
    congr 1
    ring

end OddMobius.Packed

namespace OddMobius.Packed
open Finset
def B : ℕ := 2^80
def pad : ℤ := 2^62
def encode (v : ℕ → ℕ) (n : ℕ) := ∑ i ∈ range n,v i*B^i
theorem enc_cons (v : ℕ → ℕ) (n : ℕ) :
    encode v (n+1)=v 0+B*encode (fun i=>v (i+1)) n := by
  rw [encode,sum_range_succ',encode,mul_sum]
  simp only [pow_zero,mul_one]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_succ]
  ring
theorem enc_lt (v : ℕ → ℕ) (n : ℕ) (ok : ∀ i < n,v i < B) : encode v n < B^n := by
  induction n generalizing v with
  | zero => simp [encode]
  | succ n ih =>
    rw [enc_cons,pow_succ]
    have tail := ih (fun i=>v (i+1)) (fun i hi=>ok _ (by omega))
    have a := ok 0 (by omega)
    have h := Nat.mul_le_mul_left B (Nat.succ_le_of_lt tail)
    rw [Nat.mul_succ,Nat.mul_comm B (B^n)] at h
    omega
theorem enc_append (v : ℕ → ℕ) (m n : ℕ) :
    encode v (m+n)=encode v m+encode (fun i=>v (m+i)) n * B^m := by
  unfold encode
  rw [sum_range_add,sum_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_add]
  ring
theorem enc_drop (v : ℕ → ℕ) (m n : ℕ) (ok : ∀ i < m,v i < B) :
    encode v (m+n) >>> (80*m)=encode (fun i=>v (m+i)) n := by
  rw [Nat.shiftRight_eq_div_pow,Nat.pow_mul,enc_append]
  change (_ + _ * B^m) / B^m = _
  rw [Nat.add_mul_div_right _ _ (pow_pos (by decide : 0 < B) m), Nat.div_eq_of_lt (enc_lt v m ok),zero_add]

structure Stats where
  total : ℤ
  low : ℤ
  high : ℤ
deriving DecidableEq
def scan : ℕ → ℕ → Stats → Stats
  | 0,_,s => s
  | n+1,w,s =>
    let c := s.total+((w%B:ℕ):ℤ)-pad
    scan n (w >>> 80) ⟨c,min s.low c,max s.high c⟩
def walk (w : ℕ → ℤ) (n : ℕ) := ∑ i ∈ range n,w i
theorem walk_cons (w : ℕ → ℤ) (n : ℕ) :
    walk w (n+1)=w 0+walk (fun i=>w (i+1)) n := by
  simp only [walk,sum_range_succ',add_comm]

theorem scan_spec (v : ℕ → ℕ) (s : Stats) (n : ℕ)
    (ok : ∀ i < n,v i < B) (hs : s.low ≤ s.total ∧ s.total ≤ s.high) :
    let z := scan n (encode v n) s
    let w := fun i => (v i:ℤ)-pad
    z.low ≤ s.low ∧ s.high ≤ z.high ∧
      z.total=s.total+walk w n ∧ ∀ j ≤ n,z.low ≤ s.total+walk w j ∧ s.total+walk w j ≤ z.high := by
  dsimp only
  induction n generalizing v s with
  | zero => simp [scan,walk,hs]
  | succ n ih =>
    have h0 := ok 0 (by omega)
    have tail := enc_drop v 1 n (by intro i hi; exact ok i (by omega))
    rw [Nat.add_comm 1 n] at tail
    have hd : encode v (n+1)%B=v 0 := by rw [enc_cons];simp [Nat.mod_eq_of_lt h0]
    let c := s.total+(v 0:ℤ)-pad
    let ss : Stats := ⟨c,min s.low c,max s.high c⟩
    have next := ih (fun i=>v (i+1)) ss (fun i hi=>ok _ (by omega)) ⟨min_le_right ..,le_max_right ..⟩
    rw [scan,hd]
    simp only [mul_one,Nat.add_comm 1] at tail
    rw [tail]
    change _ ≤ s.low ∧ s.high ≤ _ ∧ _=s.total+_ ∧ ∀ j ≤ n+1, _ ≤ s.total+_ ∧ s.total+_ ≤ _
    obtain ⟨hl,hu,ht,hp⟩ := next
    have lb := hl.trans (min_le_left s.low c)
    have ub := (le_max_left s.high c).trans hu
    refine ⟨lb,ub,?_,?_⟩
    · rw [walk_cons]
      rw [ht]
      dsimp only [ss,c]
      ring
    · intro j hj
      cases j with
      | zero => simpa [walk] using And.intro (lb.trans hs.1) (hs.2.trans ub)
      | succ j =>
        have hj' := hp j (by omega)
        rw [walk_cons]
        dsimp only [ss,c] at hj'
        constructor <;> linarith [hj'.1,hj'.2]
end OddMobius.Packed

namespace OddMobius
open Finset

def cumul (v : ℕ → ℝ) (t : ℕ) := ∑ i ∈ range t, v i
noncomputable def weighted (v : ℕ → ℝ) (m t : ℕ) := ∑ i ∈ range t, v i/((m:ℝ)+1+i)

theorem abel_block (v : ℕ → ℝ) (m t : ℕ) (L U : ℝ)
    (hP : ∀ i ≤ t+1, L ≤ cumul v i ∧ cumul v i ≤ U) :
    let e := weighted v m (t+1) - cumul v (t+1)/((m:ℝ)+t+1)
    L*(1/((m:ℝ)+1)-1/((m:ℝ)+t+1)) ≤ e ∧
    e ≤ U*(1/((m:ℝ)+1)-1/((m:ℝ)+t+1)) := by
  dsimp only
  induction t with
  | zero => simp [weighted,cumul]
  | succ t ih =>
    obtain ⟨l,u⟩ := ih (fun i a => hP i (by omega))
    obtain ⟨vl,vu⟩ := hP (t+1) (by omega)
    have hd : 0 ≤ 1/((m:ℝ)+t+1) - 1/((m:ℝ)+t+1+1) := by
      apply sub_nonneg.mpr
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have hl := mul_le_mul_of_nonneg_right vl hd
    have hu := mul_le_mul_of_nonneg_right vu hd
    have hw : weighted v m (t+1+1) = weighted v m (t+1) + v (t+1)/((m:ℝ)+t+1+1) := by
      unfold weighted
      rw [sum_range_succ]; push_cast; ring
    have hc : cumul v (t+1+1) = cumul v (t+1) + v (t+1) := sum_range_succ _ _
    rw [hw,hc]
    push_cast
    rw [show (m:ℝ)+(t+1)+1 = (m:ℝ)+t+1+1 by ring]
    simp only [div_eq_mul_inv] at l u hl hu ⊢
    constructor <;> linarith

theorem abel_inside (v : ℕ → ℝ) (m t len : ℕ) (L U : ℝ) (ht : t ≤ len)
    (hP : ∀ i ≤ len, L ≤ cumul v i ∧ cumul v i ≤ U) :
    L/((m:ℝ)+1) ≤ weighted v m t ∧ weighted v m t ≤ U/((m:ℝ)+1) := by
  cases t with
  | zero =>
    obtain ⟨l,u⟩ := hP 0 (by omega)
    simp [cumul] at l u
    simp only [weighted,range_zero,sum_empty]
    exact ⟨div_nonpos_of_nonpos_of_nonneg l (by positivity),div_nonneg u (by positivity)⟩
  | succ t =>
    obtain ⟨l,u⟩ := abel_block v m t L U (fun i a => hP i (a.trans ht))
    obtain ⟨p,q⟩ := hP (t+1) ht
    have hh : 0 ≤ (((m:ℝ)+t+1)⁻¹) := by positivity
    have l' := mul_le_mul_of_nonneg_right p hh
    have u' := mul_le_mul_of_nonneg_right q hh
    simp only [div_eq_mul_inv] at l u ⊢
    constructor <;> linarith

end OddMobius

namespace OddMobius
open Finset
noncomputable section

theorem G_tick (n d : ℕ) (_hd : 0 < d) (ho : Odd d) :
    G ((n+1)/d)-G (n/d) = if d ∣ n+1 ∧ Odd (n+1) then (d:ℝ)/(n+1) else 0 := by
  by_cases h : d ∣ n+1
  · have div := Nat.succ_div_of_dvd h
    have fac := Nat.div_mul_cancel h
    have hodd : Odd ((n+1)/d) ↔ Odd (n+1) := by
      nth_rw 2 [← fac]
      simp [Nat.odd_mul,ho]
    by_cases hn : Odd (n+1)
    · rw [if_pos ⟨h,hn⟩,div,G_succ,add_sub_cancel_left]
      rw [oddInv,if_pos (div ▸ hodd.mpr hn)]
      have hv : ((n/d+1:ℕ):ℝ)*d = (n:ℝ)+1 := by exact_mod_cast (div ▸ fac)
      have hp : (0:ℝ)<n+1 := by positivity
      have hp' : (0:ℝ)<((n/d+1:ℕ):ℝ) := by positivity
      field_simp
      nlinarith
    · rw [if_neg (by tauto),div,G_succ,add_sub_cancel_left,oddInv,if_neg (fun hh => hn (hodd.mp (div.symm ▸ hh)))]
  · simp [Nat.succ_div_of_not_dvd h,h]

def intModel (D : Finset ℕ) (a : ℕ → ℤ) (x : ℕ) :=
    ∑ d ∈ D, (a d:ℝ)*G (x/d)
def numerator (D : Finset ℕ) (a : ℕ → ℤ) (n : ℕ) :=
    ∑ d ∈ D, if d ∣ n ∧ Odd n then a d*(d:ℤ) else 0

theorem intModel_succ (D : Finset ℕ) (a : ℕ → ℤ)
    (ok : ∀ d ∈ D, 0 < d ∧ Odd d) (n : ℕ) :
    intModel D a (n+1)-intModel D a n = (numerator D a (n+1):ℝ)/(n+1) := by
  simp only [intModel,numerator,← sum_sub_distrib,Int.cast_sum,sum_div]
  apply sum_congr rfl
  intro d hd
  rw [← mul_sub,G_tick n d (ok d hd).1 (ok d hd).2]
  split_ifs <;> push_cast <;> ring

theorem intModel_block (D : Finset ℕ) (a : ℕ → ℤ) (ok : ∀ d ∈ D, 0 < d ∧ Odd d)
    (m t : ℕ) : intModel D a (m+t)-intModel D a m =
    weighted (fun i => (numerator D a (m+1+i):ℝ)) m t := by
  induction t with
  | zero => simp [weighted]
  | succ t ih =>
    rw [show m+(t+1)=m+t+1 by omega]
    have hh := intModel_succ D a ok (m+t)
    rw [weighted,sum_range_succ]
    change _ = weighted (fun i => (numerator D a (m+1+i):ℝ)) m t + _
    rw [show m+1+t=m+t+1 by omega]
    push_cast at hh
    rw [show (m:ℝ)+1+t=m+t+1 by ring]
    linarith
end
end OddMobius

namespace OddMobius.Packed
open Finset Table

def valid (rows : List Term) := ∀ t ∈ rows, 0 < t.1 ∧ Odd t.1
def csum (rows : List Term) (n : ℕ) : ℤ :=
  (rows.map fun t => if t.1 ∣ n ∧ Odd n then t.2.low*(t.1:ℤ) else 0).sum
def sizeBound (rows : List Term) : ℤ :=
  (rows.map fun t => |t.2.low*(t.1:ℤ)|).sum

theorem csum_abs (rows : List Term) (n : ℕ) : |csum rows n| ≤ sizeBound rows := by
  induction rows with
  | nil => simp [csum,sizeBound]
  | cons t ts ih =>
    change |(if _ then _ else _) + csum ts n| ≤ _ + sizeBound ts
    apply (abs_add_le ..).trans
    exact add_le_add (by split_ifs <;> simp; positivity) ih

theorem sum_tick (rows : List Term) (ok : valid rows) (n : ℕ) :
    Table.roundedModel rows (n+1)-Table.roundedModel rows n = (csum rows (n+1):ℝ)/(n+1) := by
  induction rows with
  | nil => simp [Table.roundedModel,csum]
  | cons t ts ih =>
    have ht := ok t (by simp)
    have hts : valid ts := fun a h => ok a (by simp [h])
    change ((t.2.low:ℝ)*G ((n+1)/t.1)+Table.roundedModel ts (n+1))-
      ((t.2.low:ℝ)*G (n/t.1)+Table.roundedModel ts n) = (((if _ then _ else _) + csum ts (n+1):ℤ):ℝ)/(n+1)
    rw [add_sub_add_comm,ih hts,← mul_sub,G_tick n t.1 ht.1 ht.2,Int.cast_add,add_div]
    congr 1
    split_ifs <;> push_cast <;> ring

theorem sum_block (rows : List Term) (ok : valid rows) (m t : ℕ) :
    Table.roundedModel rows (m+t)-Table.roundedModel rows m =
    weighted (fun i => (csum rows (m+1+i):ℝ)) m t := by
  induction t with
  | zero => simp [weighted]
  | succ t ih =>
    rw [show m+(t+1)=m+t+1 by omega]
    have hh := sum_tick rows ok (m+t)
    rw [weighted,sum_range_succ]
    change _ = weighted (fun i => (csum rows (m+1+i):ℝ)) m t + _
    rw [show m+1+t=m+t+1 by omega]
    push_cast at hh
    rw [show (m:ℝ)+1+t=m+t+1 by ring]
    linarith

def bare (rows : List Term) (m len : ℕ) : ℤ :=
  (rows.map fun t => t.2.low*(t.1:ℤ)*(strideWord m t.1 len:ℕ)).sum

theorem bare_eq (rows : List Term) (m len : ℕ) (ok : valid rows) (hl : len < 2^20) :
    bare rows m len = ∑ i ∈ range len,csum rows (2*(m+i)+1)*(B:ℤ)^i := by
  induction rows with
  | nil => simp [bare,csum]
  | cons t ts ih =>
    have ht := ok t (by simp)
    have hts : valid ts := fun a h => ok a (by simp [h])
    change t.2.low*(t.1:ℤ)*(strideWord m t.1 len:ℕ) + bare ts m len = _
    rw [stride_eq _ _ _ ht.1 ht.2 hl,Nat.cast_sum,mul_sum,ih hts,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have hodd : Odd (2*(m+i)+1) := ⟨m+i,rfl⟩
    change _ = ((if t.1 ∣ 2*(m+i)+1 ∧ Odd (2*(m+i)+1) then t.2.low*(t.1:ℤ) else 0) + csum ts (2*(m+i)+1))*(B:ℤ)^i
    simp only [hodd,and_true,add_mul]
    congr 1
    by_cases hd : t.1 ∣ 2*(m+i)+1 <;> simp [hd,B,pow_mul]

def guarded (rows : List Term) (m len : ℕ) : ℕ :=
  (bare rows m len+pad*(rep 20 80 len:ℕ)).toNat

def digit (rows : List Term) (m i : ℕ) :=
  (csum rows (2*(m+i)+1)+pad).toNat

theorem digit_bounds (rows : List Term) (hb : sizeBound rows ≤ pad) (m i : ℕ) :
    (digit rows m i:ℤ)=csum rows (2*(m+i)+1)+pad ∧ digit rows m i < B := by
  obtain ⟨l,h⟩ := abs_le.mp ((csum_abs rows (2*(m+i)+1)).trans hb)
  have hn : 0 ≤ csum rows (2*(m+i)+1)+pad := by linarith
  have eq : (digit rows m i:ℤ)=_ := Int.toNat_of_nonneg hn
  refine ⟨eq,?_⟩
  have ha : (digit rows m i:ℤ)<(B:ℤ) := by rw [eq]; norm_num [pad,B] at h ⊢; omega
  exact_mod_cast ha

theorem guarded_eq (rows : List Term) (m len : ℕ) (ok : valid rows)
    (hb : sizeBound rows ≤ pad) (hl : len < 2^20) :
    guarded rows m len = encode (digit rows m) len := by
  have eq : bare rows m len+pad*(rep 20 80 len:ℕ) = (encode (digit rows m) len:ℤ) := by
    rw [bare_eq rows m len ok hl,rep_eq _ _ _ hl,Nat.cast_sum,mul_sum,← sum_add_distrib,encode,Nat.cast_sum]
    apply sum_congr rfl
    intro i _
    rw [Int.natCast_mul,(digit_bounds rows hb m i).1]
    simp [B,pow_mul,add_mul]
  simp [guarded,eq]
end OddMobius.Packed

namespace OddMobius.Packed
open Finset Table
def slice (w off len : ℕ) := (w >>> (80*off)) % B^len
def getWindow (w off len : ℕ) := scan len (slice w off len) ⟨0,0,0⟩
def batch (rows : List Term) (start : ℕ) :=
  let w := guarded rows (start/2) 2048
  [0,1,2,3].map fun j => getWindow w (512*j) 512

theorem slice_eq (v : ℕ → ℕ) {off len N : ℕ} (h : off+len ≤ N) (ok : ∀ i < N,v i<B) :
    slice (encode v N) off len = encode (fun i=>v (off+i)) len := by
  unfold slice
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
  subst N
  rw [Nat.add_assoc,enc_drop v off (len+k) (by intro i hi;apply ok; omega),enc_append]
  rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (enc_lt _ _ (fun i hi => ok _ (by omega)))]

theorem packed_prefix (rows : List Term) (m N off len : ℕ) (ok : valid rows)
    (hb : sizeBound rows ≤ pad) (cap : N < 2^20) (ho : off+len ≤ N) :
    let st := getWindow (guarded rows m N) off len
    let f := fun i => csum rows (2*(m+(off+i))+1)
    st.total=walk f len ∧ ∀ j ≤ len,st.low ≤ walk f j ∧ walk f j ≤ st.high := by
  dsimp only
  rw [guarded_eq rows m N ok hb cap]
  unfold getWindow
  rw [slice_eq _ ho (fun i _ => (digit_bounds rows hb m i).2)]
  have h := scan_spec (fun i=>digit rows m (off+i)) ⟨0,0,0⟩ len
    (fun i _=>(digit_bounds rows hb m (off+i)).2) ⟨le_rfl,le_rfl⟩
  simpa only [zero_add,(digit_bounds rows hb m _).1,add_sub_cancel_right] using h.2.2

theorem csum_even (rows : List Term) (n : ℕ) :
    csum rows (2*n)=0 := by
  induction rows with
  | nil => rfl
  | cons a ts ih =>
    have he : ¬Odd (2*n) := by rw [Nat.odd_iff];omega
    change (if _ then _ else 0) + csum ts (2*n) = _
    simp [he,ih]

theorem even_walk (rows : List Term) (m k : ℕ) :
    walk (fun i=>csum rows (2*m+1+i)) (2*k)=walk (fun i=>csum rows (2*(m+i)+1)) k := by
  induction k with
  | zero => simp [walk]
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega]
    simp only [walk,sum_range_succ] at ih ⊢
    rw [ih,show 2*m+1+(2*k+1)=2*(m+k+1) by omega,csum_even,add_zero]
    rw [show 2*m+1+2*k=2*(m+k)+1 by omega]

theorem all_walk (rows : List Term) (m k : ℕ) :
    walk (fun i=>csum rows (2*m+1+i)) k=walk (fun i=>csum rows (2*(m+i)+1)) ((k+1)/2) := by
  have he := even_walk rows m ((k+1)/2)
  rcases (show k=2*((k+1)/2) ∨ k+1=2*((k+1)/2) by omega) with hv|hv
  · rwa [← hv] at he
  · rw [← hv] at he
    rw [walk,sum_range_succ,show 2*m+1+k=2*(m+(k+1)/2) by omega,csum_even,add_zero] at he
    exact he

theorem real_walk (rows : List Term) (m k : ℕ) :
    cumul (fun i => (csum rows (2*m+1+i):ℝ)) k =
      (walk (fun i=>csum rows (2*(m+i)+1)) ((k+1)/2):ℝ) := by
  rw [← all_walk]
  simp [cumul,walk]
end OddMobius.Packed

namespace OddMobius.Packed
open Table
def holds (b : Box) (x : ℝ) := (b.low:ℝ) ≤ x ∧ x ≤ b.high

def conditions (m : ℕ) (i : ℕ) (a z : Box) (s : Stats) : Prop :=
    (z.low:ℚ) ≤ (a.low:ℚ) + (s.total:ℚ)/((m:ℚ)+1024) + (s.low:ℚ)*(1/((m:ℚ)+1)-1/((m:ℚ)+1024)) ∧
    (a.high:ℚ) + (s.total:ℚ)/((m:ℚ)+1024) + (s.high:ℚ)*(1/((m:ℚ)+1)-1/((m:ℚ)+1024)) ≤ (z.high:ℚ) ∧
    (726647226183:ℚ) - (a.low + (s.low:ℚ)/((m:ℚ)+1)) ≤ (micros i:ℚ)/1000000*1099511627776 ∧
    (a.high:ℚ)+(s.high:ℚ)/((m:ℚ)+1)+105856-724825612968 ≤ (micros i:ℚ)/1000000*1099511627776
instance (m i : ℕ) (a z : Box) (s : Stats) : Decidable (conditions m i a z s) := by
  unfold conditions; infer_instance

def genuine (rows : List Term) (m : ℕ) (s : Stats) : Prop :=
    let f := fun j => (csum rows (m+1+j):ℝ)
    cumul f 1024 = s.total ∧ ∀ t ≤ 1024, (s.low:ℝ) ≤ cumul f t ∧ cumul f t ≤ s.high

theorem window_bounds (m i : ℕ) (a z : Box) (s : Stats) (ok : valid certified)
    (hk : 8192 ≤ m) (hm : m+1024 ≤ 536870912) (hs : genuine certified m s)
    (hc : conditions m i a z s) (ha : holds a (roundedModel certified m)) :
    holds z (roundedModel certified (m+1024)) ∧
      ∀ t ≤ 1024, |residual 8192 (m+t)| ≤ bandLimit i := by
  let f := fun j => (csum certified (m+1+j):ℝ)
  obtain ⟨hF,hP⟩ := hs
  change cumul f 1024 = _ at hF
  change ∀ t ≤ 1024, _ ≤ cumul f t ∧ cumul f t ≤ _ at hP
  obtain ⟨ql,qu,qw,qv⟩ := hc
  have cL : (z.low:ℝ) ≤ (a.low:ℝ) + (s.total:ℝ)/((m:ℝ)+1024) + (s.low:ℝ)*(1/((m:ℝ)+1)-1/((m:ℝ)+1024)) := by
    simpa [bandLimit,Q] using (Rat.cast_le (K:=ℝ)).2 ql
  have cU : (a.high:ℝ)+(s.total:ℝ)/((m:ℝ)+1024)+(s.high:ℝ)*(1/((m:ℝ)+1)-1/((m:ℝ)+1024)) ≤ (z.high:ℝ) := by
    simpa [bandLimit,Q] using (Rat.cast_le (K:=ℝ)).2 qu
  have cW : (726647226183:ℝ)-(a.low+(s.low:ℝ)/((m:ℝ)+1)) ≤ bandLimit i*Q := by
    simpa [bandLimit,Q] using (Rat.cast_le (K:=ℝ)).2 qw
  have cV : (a.high:ℝ)+(s.high:ℝ)/((m:ℝ)+1)+105856-724825612968 ≤ bandLimit i*Q := by
    simpa [bandLimit,Q] using (Rat.cast_le (K:=ℝ)).2 qv
  obtain ⟨haL,haU⟩ := ha
  constructor
  · obtain ⟨l,u⟩ := abel_block f m 1023 _ _ hP
    change _ ≤ weighted f m 1024 - cumul f 1024/((m:ℝ)+1023+1) at l
    change weighted f m 1024-cumul f 1024/((m:ℝ)+1023+1) ≤ _ at u
    rw [hF,show (m:ℝ)+1023+1=m+1024 by ring] at l u
    simp only [Nat.cast_ofNat,show (m:ℝ)+1023+1=m+1024 by ring] at l u
    have inc := sum_block certified ok m 1024
    change _ = weighted f m 1024 at inc
    constructor <;> linarith only [l,u,cL,cU,inc,haL,haU]
  · intro t ht
    obtain ⟨l,u⟩ := abel_inside f m t 1024 _ _ ht hP
    have inc := sum_block certified ok m t
    change _ = weighted f m t at inc
    obtain ⟨rl,ru⟩ := rounding8192 (n:=m+t) (by omega)
    obtain ⟨hl,hu⟩ := uniform_H (x:=m+t) (by omega)
    change (724825612968:ℝ) ≤ partialSum h (m+t)*Q at hl
    change partialSum h (m+t)*Q ≤ (726647226183:ℝ) at hu
    have hq : (0:ℝ)<Q := by norm_num [Q]
    rw [abs_le]
    constructor
    · apply (mul_le_mul_iff_left₀ hq).mp
      rw [residual,neg_mul,sub_mul]
      linarith only [cV,u,inc,ru,hl,haU]
    · apply (mul_le_mul_iff_left₀ hq).mp
      rw [residual,sub_mul]
      linarith only [cW,l,inc,rl,hu,haL]

end OddMobius.Packed

namespace OddMobius.Packed
open Table
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cert_shape : certified.all (fun t => decide (0 < t.1 ∧ Odd t.1))=true := by decide +kernel
theorem cert_valid : valid certified := by
  intro t h
  exact of_decide_eq_true (List.all_eq_true.mp cert_shape t h)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cert_size : sizeBound certified ≤ pad := by decide +kernel

theorem physical (m off : ℕ) (hu : off+512 ≤ 2048) :
    genuine certified (2*(m+off)) (getWindow (guarded certified m 2048) off 512) := by
  let st := getWindow (guarded certified m 2048) off 512
  have hh := packed_prefix certified m 2048 off 512 cert_valid cert_size (by decide) hu
  change st.total=walk _ 512 ∧ _ at hh
  constructor
  · rw [real_walk]
    change (walk (fun i=>csum certified (2*(m+off+i)+1)) 512:ℝ)=st.total
    rw [hh.1]
    simp only [Nat.add_assoc]
  · intro t h
    rw [real_walk]
    obtain ⟨l,u⟩ := hh.2 ((t+1)/2) (by omega)
    simp only [Nat.add_assoc] at l u ⊢
    exact ⟨by exact_mod_cast l,by exact_mod_cast u⟩

def zeroStats : Stats := ⟨0,0,0⟩
def statAt (rr : ℕ → List Stats) (j : ℕ) := ((rr (j/4))[j%4]?).getD zeroStats
theorem batch_read (a k : ℕ) (hk : k < 4) :
    ((batch certified a)[k]?).getD zeroStats =
     getWindow (guarded certified (a/2) 2048) (512*k) 512 := by
  have aux (fn : ℕ → Stats) : (([0,1,2,3].map fn)[k]?).getD zeroStats = fn k := by
    interval_cases k <;> rfl
  exact aux (fun j => getWindow (guarded certified (a/2) 2048) (512*j) 512)

def mbase (j : ℕ) := 8192+1024*j

theorem reported_genuine (rr : ℕ → List Stats)
    (h : ∀ i : Fin 126, batch certified (8192+4096*i.val)=rr i.val)
    (j : ℕ) (hj : j < 504) :
    genuine certified (mbase j) (statAt rr j) := by
  let a := 8192+4096*(j/4)
  have hg := h ⟨j/4,by omega⟩
  change batch certified a=rr (j/4) at hg
  unfold statAt
  rw [← hg,batch_read a (j%4) (by omega)]
  have he : mbase j=2*(a/2+512*(j%4)) := by unfold a mbase; omega
  rw [he]
  exact physical (a/2) (512*(j%4)) (by omega)
end OddMobius.Packed

namespace OddMobius.Packed
open Table
def statsPage : ℕ → ℕ
  | 0 => 0xb9824d49074d800000000000a59579baf2648346811ca09b6e417736c218715b0bc39b86bc17a0e0450d7e7904a78585ae39c95345e5872e0c96e8d25f1becd243b37425c46057da9fc1e77e99778000000000009503818031ed8a9937eb1ea53cf1f3fe3c084b2f3f215c1d96cf3c06ef2c72281a087a7b942098ec0a9f814e5e0a6f735f3abf4ac28f64a750b52eb6a42df41e3e9c8000000000009017ddcf7dfc97780c4c24a47217802114f6917f4ef93aac820f2528264f5adb6658d90d65ebe8459043aee1be131d6e7ecae1ac9a25aac833954c99831ca54a0bc366b544d1efaf7097ae482ac491c88e4ab3005c0d4af6ec4c6068adaf13a1adefc72fa6107c7c0ba7c359949e288edc3b80bbcdd6a64b64f80fddf02a80bbcdd6a64b
  | 1 => 0x849fb970618062a6c25a0e4a6cf8358ab2719186c4e797ca7b46919f1fe08a665ddb2e5e8100000000005052eeda9f0b696025e1fc5b9cc7b8ab0f4c8000000000008c35bf48ff0897f1ca827b027f86ba6473b693959e81523781856722a7bd5f7a2c91f903621a3a4abc98893472d284867a94595749ca817543c10a779d94e382b4c27f63ca3eadf09d94e382b4c2867d8eaf94f45e693aa790e47ed9e36989fc8d461e4c6a90759627fbbc117dba8d18dce981fcca5fd8dd67f4b9baa37172811cf0ed358e98ff7726b47588bf29dd0b76a853719643a1ab6e01c76c7e71f9d17e799f4f74b4a7299fac27341ab3757a9788113877a5a64113148f891a213c757daeb05e700d826c9251a9c680000000000040f6f30319b647c42dee28c9
  | 2 => 0xa6188392cbf97ded87223cb39c11a0a1c4d7955b75d530e571d2bdf249df895a0a13c8a1954484754fb87a4abc30751b7ba01df8e483958847d5e9c97ed54cb77d1d803ae6da46c9822d3da86113545051edb27a5b7eaf21952ea5a73fd5d5e37aff47eceb04915db55cf6be88d51eb4fa0b6eeeedf1e3707478bd3094159b5fbf30445c80000000000095492273767b88c926b129da7482c4836e667c7d4e440808a326ba1527b97cd786158d9b972f3236a2368f86517f053a73f73a83c5987647f00374788727a0cb50116cacbf0f742c6fa48bf2a71b8537f3a50c45677c175e0ac86cbdc50f3a4a81d11070e98555b25b87468c69161a651eefaebbda9df2e9794d92ec505bad5c637446d187d23eecb38f687ee22719fe87d23eecb38f
  | 3 => 0x8938519cca1f77b0f549889f892a866641eb9ae1e9df6d2b7ce5e3584f0598b242c0eea392631cb12b4d70091b93bf698591429d1c9289540ba039ff718da8e438df858141914d3c90516c3a6ef86edf0c080af56f4931d9650680c0646087af4f693ea0bce15ded3a0cbc629b94c5554d8a7d1ca70dcf0f9498d4abba95a4f65a93959b7e4e52781deb9b887460f6368dc97d18ac4475a22d35b016855fedc29d36944982f63f2d7c6be4d28216804069dd01c7891fb2bb47b57381c9f5d7ea83c434caa79d94429930fea67ad492331caf7caed5e3175785e455e68f69655c31aa37cd68ae0e709f23927710c3fcb765f63237e8f467c2b2a988768d5653e02e936dd539e7560a8abca433b7f78ce1f428e37b67e8eb74de1d81754376904b
  | 4 => 0x9e2861d8eaec7294c9c0c25d9e2861d8eaec8478f4f363705dd0d9cd6c486d321a7298f09ad3f82c743d7dd9ae61d2c697134701e5e59c109bc3cbb17558bf2bedc08189314260828d337a35e96a6e496268f41e6ff25bb1e3c081000000000069df87c53d87709f2b820ed981829b13a0466a5019f17229783a745e23328ec903ba29767e5a3c7de6f77ef8b89c6f5590ae84f1fea47bf91f5a39eb8c00e90f4ad89ce46214ce2480000000000091bd486f80198be53a31d1a473bf0598102f7f8986b261da87e3250937da6b975cb82e8e6fc896517ddba118a60baefb7be2164f15039ee95fb95b3988b452f3fe206dd3f67343516dd3f67343518f24718751747f6ba3ab823a890cfed43a65800000000000545d85148bcc5484ed8c25b1
  | 5 => 0x8f170a7ccfce7609b25dc6e18bdd81cee7708daf74b19e1e72a988158b28763af07eeff881b4575817b56c13f66d102079487649905283a9889b944959ec2a503921609ba3689e2fb85e07b5a88a7df8a20d4f4ab352f958002a86c36f4aee5462d02d53434576d4cc501c448a0cb037ecef719ffc1e0dc87252ffc37bf6a0cadd21465c7a20415e6339956c1eabc2f088e9d04529465e22ede63f3f6015382674da8fbe3fae583f77a381082d3a836c7c9e85398bc69128436d733efde0378d8392b4047b7591269ac7f7f87e600330ba778f718cb3c1b88384f4cf7f6b52cfa167cc86556e34fd3961bd84c604fb057ef44cbb3a67acf16a399f5e904219babb19770845edebe87a361ce55103800000000000621452cec62a69e4aa42253b
  | 6 => 0xad006ed7f2467e77237b5d099b3ee323a02baaaa0b63f88f80000000000094b955b99be0889ccafad98d751e4eca92e885e3ed2f60cc8615b05ad8b566448fb545cc7a2a84ec17399659fa6ec7637fd5555555538cc2cef1f61f889f437f85546fe11d24fee17337650aeab8975a4dad68e97dd3b2f5df9a86285a9798408d459fe8e1a569f5bb719b2675e8b9d1a0078040de13a09c6064d2dbb53465c94c79e1c2982d6f0a275c6f427ebb1d54826ad054993b96e7b2f3ddb58000000000008d8e2666ca478cc92c819c6d7aee930ef6d17e09b44e78b88e56f17141445dca4e32aa2464eead7c2b4ba1d1ea2cb65d79563b13269b9eada2527c6a985bce4740f87a7e29b22e2c9094140e3a4e8eeec325552764d0ceda7bf3752f804e8c63
  | 7 => 0xa104ae99b8ef7ffe4912be498dc3736cca9b9320ce0a1ae87635ca1ee1907aa9d0e31db3b5a5331e8133800000000000a5c08256b8e39b8fe311b3387e43d77b4e218acffce97e1890f12a9e8aac726bcbb5396f78c1f025c20a91a21bc98a886fd6ba5143ba758d6b70c58f82b6270cbc216aa2545b948075118ddbe85b88e1d4d32d0a75f1da61eb5079de6d695cf4878b34c8e88b669426278ef36a68fc01eafe88532e2938e17693011b78da78a3ab5eaaca93b61b17830974ba4533af3d93b61b1783098a883d6cd12168c07922d9a78183571cc61490eb60db50577af2c082d6097dcce38d4daf8bb508ea3c007909a2cb530c890ea7d09f388f6ddca258b47a5894aaf08d7e8cee0ef00481735e393dc856f9399c4928589a6065f518
  | 8 => 0x8a9e093215f27024e6bd0625857d82bf938d8295b4bac62a6ab012820ba57c42aed47d798c4d9b4215f0798683b0c37f87f03950c39d9f2113667842800000000000965a8326204f95673b33214275fbe4b6638e91cc095c0c1c94c88b87be2a7c437af19ade93cb7b02829f91e6d08e7c05749f969e43f491e6d08e7c0595ac46bb73697910e3ea1f8481a1f6febbb683a94040a8396c4cdadb161c7325b7734d158aa14987c24674d1d8841bbb74d1d8841bbb8cc4f875c24c6f682c72f2f56fef55be53f492918bce88b36e018864609a710915138bd484d6917303995a6eab20d2d65cb22efff5779cbccb55e2677882656dd56994bc72178f1d9292214adb8976d4600513ea84d275dab7318651686545d3718e9c4d683383811f696058
  | 9 => 0x85e752b141007032cfc0971f78d5a0428ad495b03743fbde7573fac2a17d90b6d390858e9120040ff8a67f101e9523f984562196a70c8958fb380d4c6f32ace6eb646f61b7751798a791b702c3437d331f282cf59a2c1136ec558357b95159556b26d05ea0828252dc092ff3851d8a15558674bfae91d28e7c54089ca15688e354d0d4337103fd432e10757f92a6585792ebcee8c1ca7dd30f535a8b892d62a0f9ba8f2b496c915a75ea36063b1088b567b33b4e85b83e955a4a71fc35fbcaed7dc858158969adc08f6d06617e4452b4225fad408f6d066189fdb3f2d2cb51b808c07914662beb2ac7c181d6c4cf2e3c55406cb3ef46564d205361d18872e730ef2369f8ac5a5a968118ba0098d6886a0db0b3955a02996853886002e531ab99
  | 10 => 0x883767d3168b5be7719afc016c115f823534805b7a30d61467f1fc4d19937bc84b6dc5eeb8aeecb2fa5b6f87405dba89b27ae158cbbf8d5e16b361e072104a85dba1864520ffe3949114d0d0d8857c080f71de308941e963d87893481dd805be78557979fb187cacd554b570828dffbcd9cf5bf03af12b7e6f181c918b9988dab7d9518758df2e65ca685f8b96a1f4bca48e636d175d7c16e602684599fed80f9bcbb1a5474dfcab7cb7a3cbd091ae95e2854384818f18c089b2508da1850a1f5578e6f86482a974bcae43ab7ccc2920be35a4dbc9ba2b3b80000000000063109f1ef3406b4a66c4f02280000000000063979a63a27c6ce655c06a57813c56b96bee64786a71bbca7e080c2cdb1383912c3639df63296f9069dd7761199674c5
  | 11 => 0x898774db4d0365280f91a586662d55e02e2d883a8a03f42b6ea83965dab2721c3ba61ca9a54382b9f5167ed2b90d1d8181a813bcc30e8857b356971c758f1220734281d534785e08934d9a05aa697ada37af98bd84f42c7e52cd8e76e468e3fd7432f8e980b47c380c0b6fc58bbfac8c27b570b7047557ce86b79c0504a195db68a7a0406f7b94e9a04591e9862b16cf8a1df08135966f78f319e2427ba8978e7d07941dc8d0fddb71bb97a6fd1084e22c93af679dd74eec5f957d903bd56ccf8cbe68cc389b938b3c8cda0b7b0130f5b4e481fca856440c962c992ba6bd7efb018c59e68b81c450ab0a83f1423a339c6d50ea2f80d0719c0945e289898be3d824f65bba3c8d76fd5bba3c8d76fd83ed84678c7268f1536fdb3375ea2c9da05c
  | 12 => 0x827b93a3fce66a3f33b2361574b85b7de2709e24ca9e5f3b68206b387c2e9bf806ac4e499b698e28657b739aa1ab977f975b0145cef29956f025502e79ac8c5507118caf5a51625d877c152cb54a6c6048dfbc3a6d25b5c47359817147f62ab863feb8a40b3b66a3245b714896f406be58a37d1c44991e288cdd8f4cc3ee9fec865c26f47fe8a79aae629883d43ea76681d21249054645f41824852a46656804093a9a56143d4f077d0be70c304696a21ffc91f395144f524bfa7fc997ff90b893496915b02d99a9e9ffcbc17dedb07cc0d793dd29eaf9ff9073ae3b69457ae8230d88347f4554f8fe4e8896d00f9eaa718b6d9e2ca08003fb9e3fd79b494f30ba9d7d3d9291f0a78cfd1837c3808153be9f0cf868d947dfa81871b04863ce95
  | 13 => 0x9a28016e53317de7eb61ba308d8761f897ef882314fc5de972d5d8c7a5b28670e8a200569aea6e79e15579ba995292dc7d4607a6b6008d13fa3f506678f13abab6468102665a4a7683a5eea8cb236da4b84140f37414ee75748c8b21536a4c986904d3051b8b6f91223318b787a71693f2446c398b18b3897b550ae8425291ac02495fd97a5ac8804d9991ac02495fd98f697985fb1c78d44a5af7b18a59fbc9428d982d9cb6be5a77b3a7ecd2fb7edb41f2dfd18637cba772a97083d193adfb77eed2d8fbe19363ddc1fff77fb987dcd72e85f87f0501da9498745380497d85b83197a493c7c2e8cd849388be5e67077aecb4bb9d2683de93b77c05886a24ff671757149dce2546647b13c069c1817054ca43e362a5dd2f2ea265e1a65744c7
  | 14 => 0x8835c3457dec67a997024c578835c3457dec8d232eae80427270b8645ec87fbbe0311eb7ac92cc27ef0b78f66adcb883ac92cc27ef0b87860d2006fb5a1e2836f81e68865e7fa7809fabafe1634e7fc9f2df1a238d965fca8d8d8be16abefafa721a7cc8def0764b8c2e7f9997824a559ab37d98405acb4f8ccf7bfb2bb58d652d8fe3a170eb74001005735f8e6c8120812cc771e1b86dfb5975aa087a29d7bc1b19815e66b00b4d6811227d9729811510594e8c81000000000064850f8db7dc7681134f3dbc8d62f18915b465337585a5606f4a9ed482519deda835303979a27923f82b9d769cde38d69859bd0d19a77e521f67c85884a1c33caee98c6a7133e76b76deb61a572b794358d1acbf81bfe99a1ffd590c8544683e783e7e1f3d27
  | 15 => 0x8922aa60f0b362bcacf0962f712e5db7fc3988954ccbc082664e6914eb8685662de44241a5621c08f975759beaaf5a4f8f8115d9f8738e14b7a0fbff7c23e6fcf04d89b738c02dff8687ffb36f0871583eb44b6d7fa943b90ebc8004a07ebf815ca003a2302f739855e23f219bab66ab0a807c34572694569bab66ab0a8092061cf523027a00c52f56547c50326c32348652932cc0d86ca9fe4280cc78505a80d7c28ce183c5ad4571a7b044ecd280699d90c12d89047413ecb677b4a5cd06d478d11077c5169902f2df81ce7b0a9f601470944567b6cfe380ebc621ecad62ee2f6c6e986fb8d0fc12da85686d838c5f67db3ad4885e6bda875cf8569e365548a262800000000000983bf890ae4c80f4d0797a2c4939c057f2f55d80d11db0e1
  | 16 => 0x8e00dff52a875458231b631a5d04dddf5c47980509cfef587f042ed97d0f93901e5105dc8de2363f7c0674f0080a939f8c5ac5dfb1458b3f5333dee9666ca4757df7707b85581333a49f723cee5f7ee8257ba08e9a1ca4f93626a2637ce7268f7f00eebe2abc8fb1c046a04288ee9ae6bdc66c6a25c3da2a6c6a25c3da2aa34b24f87d457adc99297aff82b3d80a41768a46056623286f629a15662983edc66a53b988c41af2319765491169b6e46972d84be2029abcb5555d687b520786af9c8e00236aedd88990e8876a8d6dc11b62f4068990e8876a8d8000000000006525501dc56a71d7177954dd89a2a207da8e6eb5d39d027a7a3fedec988b9a14629d0c427ccc09ed952799e6ae8c9a0a818178a4c3355b572e52cbee5c9e91905d06
  | 17 => 0x800000000000573eb11d9e216d4a4b7dd99184256bd91da36c684e7cff456d144d1bab2e8ff563174651764e8c813e40880529839706871bc1885a876ebbe7ac72cf70a7524e1dda8ceea38515e076c5b2651fdf7a5b2e97cdfa968e7ee30f7e7c675b9e635d8cb3adb7b2a2900084e50f517b36d6b07fde8bfe431834669163ffb6f3cb74ecb875bea27ea0863b418a9dc3a3c45dc97962082b20a796b6e84cac42816ad7e51e2b4f5b7ccff1dd4f832d1372e793c5b2973d42775c2f21207c8d9e28db84de89986a7fbbf273022515f37b7904910850c59d292668928975ca068793aa961b49bf4bc5a025b5f39198763aa462ae8a948455f94aab87c2026e4a166fa4f9880d66815a77fc0fce83469be2fb1b6542d9d0354665d02d225233
  | 18 => 0x8ec9e38f911172000592abb08c9bd9c083fe9a57da9d14977b3f0b3d9f899a4f52148c008909208e78d76f255533566e86bf20d134c6941f6c53d9da7dc92b3bf380837211e95ffe92acf10a79b67f1526456ec6822b827e34b58a09807c90a46d62245d60318405bb62c8d89402c3a0d7cf7355cb8a02d49325c1d065128b4a38c91fad63c82447f1037920f00ecd1290bea9f19d8e6e29b0010fcc746fbc674e4083eb49d9af93660790b870a3660790b870a388be256722eb63e573c12bb76522e44c579487c9fbc3758e628d54a63c0d74ed1c9aa835a6d7c55c59ac7dfeb4b20c41a53952787af58d9ec73c9f386d7083fff1c97a999f897afdb3401c19be3f7b43b478a0adb2ea79f7f39387a99518ce9f6a6f23255a957d3b1a8ddfbc
  | 19 => 0x9162b2d0e4966b943ab9e0cc6f2ccdc5e35681c16f18afa8694762946dc4752c3b689ef192830e00a1f3753609682a9692830e00a1f3925403f1ad3d7ceb4183fdc77eb444e3c67ba94febc4b1807f8000000000a3dea64bf90e8100000000005fe86a8f48e7677ba2c7925c920577a7625e6e484c62d813920577a7625e81093ae5dc2568e75fe829167386e41b72ad911a2bfd558479cf5ccf90e490d5e7b911398bc2375f86906dff39caa99375aa3b6c26a8949520c858c974f5823f1d58921bc8772f148bbb8439b4196d4e694d404a71800ed22fd890756c41e1da77887344531a7a147fb440d084c5f74602e85e373e7b519866202aa8dfa48b45e3d1390376ff9ca9cc04845661bd7d7583651c71f49265489d0aaee467b399b5c60e
  | 20 => 0x98404a9e6b617dc85b9600409680e5917a7b83eb8cf6cff35b603d9bf11f795e43667411987fbe9e96707bfcdfa2d7cd8b14b7b3959691167abeca4a78375d39ed0b8cdbc7579ecd8f6eccb47c8b697afc9066e36a0bda0b74689a77fbf4d40176d472479a30926ed090d7668bd45b76ddc46d879490528d82cbaab9e568967ebdf8d7a97690b419d9887e3959f69ae9a922baaec87d7c1a1bac5e73977a150619c597030be7c59e7feaaaaaaaa288320c8ce86f8144b5071db5573882dec691573882dec69192dcf5dec19e754b0e913b7b8e21d886166f800000000000646ddf646d936c3f4ed2e56b8b873efeb10674f8f99c8be277de5206cdaa981dd4ed4bca7983a8fd061f96e25567d96c82b688fcf2fc62a6e4f449d574eb870b3397
  | 21 => 0x88c8561d990075eaa81394f37e07c2a2d513abc12c7ce23a79b9196d33f79b9e7efccd2591c1b1c892c778c5fea615018d37781ed395890fadf8ec6e771f9685b0ed809b407260279bd3dc96a6f67d76b1506edf827b5c19963d9fbde586ddfe78a8c3f5f9509fbde586ddfea0f079f2327f6ded3f053f399daf730e8dc1864afe6e76a7550f32f6e7d0621d8a0825268a3a65fe9bb3688be1674a2478eb5159f5ba9666de3efc8e7b96bb10e7a68e062d9be266839c961498206cbd58e4268170b3863a20c08000000000006093e7c6dd016c0aef6d0b2a969195328ae170f771cda26584342b2c948a994c6f99dc6c7bbda2e697708bcffd63742c935b425f9e6976f64f61367b81b1eea38bf18000000000005b558f1ca26b5b558f1ca26b
  | 22 => 0x94b402a84e2b7b0c33dab3397b0c33dab33980154a8d019765694ecfb27c6694800543b6825b2468119b6f3d08d7c3e17d45655c72958f472983bb3176a72810c9907abaac10c1228bdedad011a57801e35d6d327afa10842e6f99abee713a707a08793303cd99abee713a708197b926040c6579ede8783d6c1ef53bc12f9139752efe927a7af49706c88e3d09c23ade86a434405b6e6e54b2f67427777e24580216c0437adc52ea7d8fc1f28038bf837adc52ea8cb79625765e6da751b407d37e85c99809ee99943905e7ea7d44638832137fa71456c1f2879c83c3901571c41c9b6aab8335e5a2f5f8828778bf5fc369cb1e4b38f46dd9785e134a83c905048a125fa89b1466b46fb899e3e6ba80943bb9d91d379bcafe32db3b60782cecd6
  | 23 => 0x883732f0a04067bc4bb213a078c034cc94079c4836af9c8b7dc014f6437889d69f3a725c989c3e38989680000000000087e4695c32ab8495a195eadc75685f03891582382ed721888419bb0e4b9f636907c63dbd6a2fee28785c8336c83418005b6cf108bc1b652b00c02ff58a153a589a5a76e9ad7a9e1a86c53dbfc2ada0c3dc1a834c7a1a84e5cbd98bffbfdd243f92362e437a9e776ac47d49a68e31761c1caf87e3facf0e5f7561a1a2c2957c9466d4d88399a14af067407b01a00d8ae48e0f66a490069541a2024712730f86fcfefc91fdba90eb8c908dd5cc1ddf74543fa4d3378f8987415b3184d5bf09e8fc643ffced1e2f68b94f2fbfe18fb979b02fd9703d76d3b9557ae8668b6f5f8d2117dc6b0270a136b2b5dc7f8d75948567
  | 24 => 0x81dc20560a6e6ae79b6af03e77c75bf3695e8dcb71fb1c1b75853dac0724784a11c54d6f9a33bfad096e7ebb3740c51c90d0d97251f78736dc1d2d316dcc731f47c9841f0766851680000000000051ee7942864b57dd90ae46979a91a575d33a7e262c1a9171985f4b618fe180df8e38e15a4d0e66d0d5ba551b6b48d1b0aff2590372d07c5d952abedeafa4e881b1f280dd79bae5f56b60526a0b5e794370178bba9cb4ae41f7647e7920d0d14195354c38c80486c074e6203f63e7d0b11a0575269b373d668845c5a1fe9276e6b52b5655830683f6a960874d3af0304c5dce3305475477aa4971315298f6fd11f45879684abc0b1383cc002fd79c9efe0a3f5fc77f34a1c4470991330effef7880b7e528dc105f282dfce28f6c9ce41e65c8
  | 25 => 0x90bf812f1db4753400de29b983bed82763308f49e1e8e91b7b46e396d3e388942736c930823cd72d16d764d34116e8e67709d03787849d3b3f9b467e6a2fd4e5544e9d19786dc7d094c7a3fe8e6d6e53955907798f1b3173a21683d7c26b339c582f59fe48fd5e494e1fbe6f911ac88b3e507188e20acaa67c226eb6f06584496fbd116a6bdf39ef4fb876a15f1b3dc7a3b6722486b17f944206011d874862d98f1c982f59ac20f4787d4be03c4b8d22d54a5b858c0941194d0177af9fd01eca7a907cfe939b952eae1104d377cadbe3dd8192d39878100d8be0f071a178732e6664e7d179e7e1fbc568800000000000673e0e9f2a45799098a79d078def948ae1b67a3a7519e10c874ceb547a22845a9f91d6ad695f4a3450b67ca00a978477
  | 26 => 0x8d2172b80e1f6516c8a180568ba30916b0f39391761e8a34709d94e634f8910c247af3ff91d1a1e705f376d4300e0d3e89124b2c1ced800000000000591498320b4e6069bed0bcad87533d7324b160d17b03281d670a3f6986068ab1ddfd02e6697595c966bd6b1529bdf2879bc41635260e76713495ea2194846b720f56bd08f160f6c67b0771c689bdba54c6e5b3f381d98d52b7ec6f739bfbe61271d8abfa4c3499af7699e34e7d072b9e7c5592ed03929aad8bf2819bf32d7bbcd601251489b7600437608a1f595596cf66d73b4e13b369bed526e1cf80eef2f13bec511adaf523c05cc3182604d58000000000006fa294f8cca97976cf2d94cda38e3763914e7e4a26129c559ac95cdf2f418109522b28e564891615032869a019ac0fd8
  | 27 => 0x8b2c1278e6366c501e87935b6f55b51e69c59131ca593e1e71fbc8effe467bdbad049eeba8ae35145eb08000000000009d5c66ae957b92123272988c6ecf7250b24c911027cfb4ff8000000000006434aead3e7b6c5de42df04498b69dd67c4e7dab1bf701a97e5d9f54ce70816b9bc39bb0674953a8fa8b6ea9f04d5d7180e178d5ff016a6c1d60977979655383ff47800000000000587ae08757cb61ce2ce6a6de9c13a628d290767df0d3ff6d9908da176626a992fccab02f7d160feeb1b7a992fccab02f89301441a475738703ed251e87cbe8b3952a8afe865e679f6d08bf68bff97888dc1ff87f800000000000540857361fbd607fcb54cd889526dfd338b56d5a59a289107c680a784bce887e535fe4a66a93f8160844818434282293
  | 28 => 0x9cbf70df438c772ec9ca266081da2615e3c680c9d5d5cf9466d0e25409c866d0e25409c897e2d5212555784030220d258e7eae676691a8433198f6327efda7667b099d8cdd39edc09aebccf561a47a20cb4c10628f771ea4101781dddf2b6c6d543108858bc55ae56c54f9c1914434479ae076e9a35f50da7a2417c9038ea40ed16706a9800000000000a0919abf4553818865c1186071466b01b4fb77dbd7b3cf868dfcfc5ff9ca7348cc791c9e835b8def94308e9c559f4e316c97fea412956cd968eacb6f92ad65920c0b7b8d5de3b4d28227f86fadd79be95f160e9c7c942861e6f89932068f4fe081eadea7e2be583e1d16098b59a83e291a028976ead2413d6eef38b42b0d859dde5879c18d4d7044e3205e7d9f72afa78d4d7044e320
  | 29 => 0x9a5d0913241e751ccbf4038b98cf4d9c32b59cadf7401efa800000000000958293324b7a8bb65826e14c72f6a7ff2c8f7bc1b1a0ca31931cfa76406f7ee9aee11b5e8127f5ab59ca90dbdbfeebb27e1f959cbbfa8be5046f26248d20dd96d9697a05fe81dd918ab6887940ea859a2c1d41aa6ebe0109b8cb7523f5240c8e891e1f48b8fc68ea9f6dab2e6bb30fef6b8a92d8d05ba2527745e87d7dc37cd80d7c5995959e122b0f68767fe70817af8ac79404eb3d82497b3be8dd62618a6a7a96697ddda92f1eb25de71373767f75d69c17e7ac1713fb23ad8d977a5166867b7b4471d91484998ede1834868c671a6339731be8517e61845236adf88987a315e63655491df96c0a3c4f78dbf8de778fda7dfa26936c803229bbf78acbdc234ff2
  | 30 => 0x8560bf91df1b51fcb82a056d59a2b672ddbfa6fea81143de800000000000966f09c84fb6946dae481fd47a349fede2e68830db7c52f08b357d5e53ed5cd175feb3448ae0b99f4e77907ef028aa487657a33ab78f7d3f2003d0a5850e1dae2c1970b613f40069784d9e5d64d896776f19fbfe7e5b9e6d219e959de6cebbc088e4c0ddd2565b229edee588644211f3cf8a9f1026b816397953cf9be1f99f1026b8163984b173c8a7886945fe3acce47326db57f3ec9d734e5400647a6a8fa9453797dc48ebedd491eecfb771ae7efde759306982e632669e1c840fe62dd92f6ec1964cd07273c1ce7860fd825313647f0d695fe267fee36f3e011ae301816de8761e4d6b1725cd1a956ef499168e90876d33d7e3e75e9e55875b976832bb029966
  | 31 => 0x9c1bf08ba015749aa0882a3e9620cc21712a87119ac7ce93583abb9b56f759456646017fa186cce9ab247800a1ac46c995e7eb42ef59aa4912ef91df7e45b3e5b8c5a9a2f98d915d892486c65211773e5d3361ac773e5d3361ac860de70342966b00507398967bfd2f9627ba91a1cc054723730d0c07d5c17cbc3950e3248000000000006690e48bd174696ce94595a1
  | _ => 0

def readStats (j : ℕ) : Stats :=
  let row := statsPage (j/16) >>> (144*(j%16))
  let read := fun (k : ℕ) => ((((row >>> (48*k)) % 2^48 : ℕ):ℤ) - 140737488355328)
  ⟨read 0,read 1,read 2⟩

def reports (i : ℕ) : List Stats :=
  if i < 126 then [readStats (4*i),readStats (4*i+1),readStats (4*i+2),readStats (4*i+3)] else []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedReadGroup0 :
    (batch certified 8192 = reports 0) ∧
    (batch certified 12288 = reports 1) ∧
    (batch certified 16384 = reports 2) ∧
    (batch certified 20480 = reports 3) ∧
    (batch certified 24576 = reports 4) ∧
    (batch certified 28672 = reports 5) ∧
    (batch certified 32768 = reports 6) ∧
    (batch certified 36864 = reports 7) ∧
    (batch certified 40960 = reports 8) ∧
    (batch certified 45056 = reports 9) ∧
    (batch certified 49152 = reports 10) ∧
    (batch certified 53248 = reports 11) := by
  exact ⟨(by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedReadGroup1 :
    (batch certified 57344 = reports 12) ∧
    (batch certified 61440 = reports 13) ∧
    (batch certified 65536 = reports 14) ∧
    (batch certified 69632 = reports 15) ∧
    (batch certified 73728 = reports 16) ∧
    (batch certified 77824 = reports 17) ∧
    (batch certified 81920 = reports 18) ∧
    (batch certified 86016 = reports 19) ∧
    (batch certified 90112 = reports 20) ∧
    (batch certified 94208 = reports 21) ∧
    (batch certified 98304 = reports 22) ∧
    (batch certified 102400 = reports 23) := by
  exact ⟨(by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedReadGroup2 :
    (batch certified 106496 = reports 24) ∧
    (batch certified 110592 = reports 25) ∧
    (batch certified 114688 = reports 26) ∧
    (batch certified 118784 = reports 27) ∧
    (batch certified 122880 = reports 28) ∧
    (batch certified 126976 = reports 29) ∧
    (batch certified 131072 = reports 30) ∧
    (batch certified 135168 = reports 31) ∧
    (batch certified 139264 = reports 32) ∧
    (batch certified 143360 = reports 33) ∧
    (batch certified 147456 = reports 34) ∧
    (batch certified 151552 = reports 35) := by
  exact ⟨(by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedReadGroup3 :
    (batch certified 155648 = reports 36) ∧
    (batch certified 159744 = reports 37) ∧
    (batch certified 163840 = reports 38) ∧
    (batch certified 167936 = reports 39) ∧
    (batch certified 172032 = reports 40) ∧
    (batch certified 176128 = reports 41) ∧
    (batch certified 180224 = reports 42) ∧
    (batch certified 184320 = reports 43) ∧
    (batch certified 188416 = reports 44) ∧
    (batch certified 192512 = reports 45) ∧
    (batch certified 196608 = reports 46) ∧
    (batch certified 200704 = reports 47) := by
  exact ⟨(by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedReadGroup4 :
    (batch certified 204800 = reports 48) ∧
    (batch certified 208896 = reports 49) ∧
    (batch certified 212992 = reports 50) ∧
    (batch certified 217088 = reports 51) ∧
    (batch certified 221184 = reports 52) ∧
    (batch certified 225280 = reports 53) ∧
    (batch certified 229376 = reports 54) ∧
    (batch certified 233472 = reports 55) ∧
    (batch certified 237568 = reports 56) ∧
    (batch certified 241664 = reports 57) ∧
    (batch certified 245760 = reports 58) ∧
    (batch certified 249856 = reports 59) := by
  exact ⟨(by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedReadGroup5 :
    (batch certified 253952 = reports 60) ∧
    (batch certified 258048 = reports 61) ∧
    (batch certified 262144 = reports 62) ∧
    (batch certified 266240 = reports 63) ∧
    (batch certified 270336 = reports 64) ∧
    (batch certified 274432 = reports 65) ∧
    (batch certified 278528 = reports 66) ∧
    (batch certified 282624 = reports 67) ∧
    (batch certified 286720 = reports 68) ∧
    (batch certified 290816 = reports 69) ∧
    (batch certified 294912 = reports 70) ∧
    (batch certified 299008 = reports 71) := by
  exact ⟨(by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedReadGroup6 :
    (batch certified 303104 = reports 72) ∧
    (batch certified 307200 = reports 73) ∧
    (batch certified 311296 = reports 74) ∧
    (batch certified 315392 = reports 75) ∧
    (batch certified 319488 = reports 76) ∧
    (batch certified 323584 = reports 77) ∧
    (batch certified 327680 = reports 78) ∧
    (batch certified 331776 = reports 79) ∧
    (batch certified 335872 = reports 80) ∧
    (batch certified 339968 = reports 81) ∧
    (batch certified 344064 = reports 82) ∧
    (batch certified 348160 = reports 83) := by
  exact ⟨(by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedReadGroup7 :
    (batch certified 352256 = reports 84) ∧
    (batch certified 356352 = reports 85) ∧
    (batch certified 360448 = reports 86) ∧
    (batch certified 364544 = reports 87) ∧
    (batch certified 368640 = reports 88) ∧
    (batch certified 372736 = reports 89) ∧
    (batch certified 376832 = reports 90) ∧
    (batch certified 380928 = reports 91) ∧
    (batch certified 385024 = reports 92) ∧
    (batch certified 389120 = reports 93) ∧
    (batch certified 393216 = reports 94) ∧
    (batch certified 397312 = reports 95) := by
  exact ⟨(by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedReadGroup8 :
    (batch certified 401408 = reports 96) ∧
    (batch certified 405504 = reports 97) ∧
    (batch certified 409600 = reports 98) ∧
    (batch certified 413696 = reports 99) ∧
    (batch certified 417792 = reports 100) ∧
    (batch certified 421888 = reports 101) ∧
    (batch certified 425984 = reports 102) ∧
    (batch certified 430080 = reports 103) ∧
    (batch certified 434176 = reports 104) ∧
    (batch certified 438272 = reports 105) ∧
    (batch certified 442368 = reports 106) ∧
    (batch certified 446464 = reports 107) := by
  exact ⟨(by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedReadGroup9 :
    (batch certified 450560 = reports 108) ∧
    (batch certified 454656 = reports 109) ∧
    (batch certified 458752 = reports 110) ∧
    (batch certified 462848 = reports 111) ∧
    (batch certified 466944 = reports 112) ∧
    (batch certified 471040 = reports 113) ∧
    (batch certified 475136 = reports 114) ∧
    (batch certified 479232 = reports 115) ∧
    (batch certified 483328 = reports 116) ∧
    (batch certified 487424 = reports 117) ∧
    (batch certified 491520 = reports 118) ∧
    (batch certified 495616 = reports 119) := by
  exact ⟨(by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedReadGroup10 :
    (batch certified 499712 = reports 120) ∧
    (batch certified 503808 = reports 121) ∧
    (batch certified 507904 = reports 122) ∧
    (batch certified 512000 = reports 123) ∧
    (batch certified 516096 = reports 124) ∧
    (batch certified 520192 = reports 125) := by
  exact ⟨(by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem all_reports (i : Fin 126) : batch certified (8192+4096*i.val)=reports i.val := by
  fin_cases i
  · exact checkedReadGroup0.1
  · exact checkedReadGroup0.2.1
  · exact checkedReadGroup0.2.2.1
  · exact checkedReadGroup0.2.2.2.1
  · exact checkedReadGroup0.2.2.2.2.1
  · exact checkedReadGroup0.2.2.2.2.2.1
  · exact checkedReadGroup0.2.2.2.2.2.2.1
  · exact checkedReadGroup0.2.2.2.2.2.2.2.1
  · exact checkedReadGroup0.2.2.2.2.2.2.2.2.1
  · exact checkedReadGroup0.2.2.2.2.2.2.2.2.2.1
  · exact checkedReadGroup0.2.2.2.2.2.2.2.2.2.2.1
  · exact checkedReadGroup0.2.2.2.2.2.2.2.2.2.2.2
  · exact checkedReadGroup1.1
  · exact checkedReadGroup1.2.1
  · exact checkedReadGroup1.2.2.1
  · exact checkedReadGroup1.2.2.2.1
  · exact checkedReadGroup1.2.2.2.2.1
  · exact checkedReadGroup1.2.2.2.2.2.1
  · exact checkedReadGroup1.2.2.2.2.2.2.1
  · exact checkedReadGroup1.2.2.2.2.2.2.2.1
  · exact checkedReadGroup1.2.2.2.2.2.2.2.2.1
  · exact checkedReadGroup1.2.2.2.2.2.2.2.2.2.1
  · exact checkedReadGroup1.2.2.2.2.2.2.2.2.2.2.1
  · exact checkedReadGroup1.2.2.2.2.2.2.2.2.2.2.2
  · exact checkedReadGroup2.1
  · exact checkedReadGroup2.2.1
  · exact checkedReadGroup2.2.2.1
  · exact checkedReadGroup2.2.2.2.1
  · exact checkedReadGroup2.2.2.2.2.1
  · exact checkedReadGroup2.2.2.2.2.2.1
  · exact checkedReadGroup2.2.2.2.2.2.2.1
  · exact checkedReadGroup2.2.2.2.2.2.2.2.1
  · exact checkedReadGroup2.2.2.2.2.2.2.2.2.1
  · exact checkedReadGroup2.2.2.2.2.2.2.2.2.2.1
  · exact checkedReadGroup2.2.2.2.2.2.2.2.2.2.2.1
  · exact checkedReadGroup2.2.2.2.2.2.2.2.2.2.2.2
  · exact checkedReadGroup3.1
  · exact checkedReadGroup3.2.1
  · exact checkedReadGroup3.2.2.1
  · exact checkedReadGroup3.2.2.2.1
  · exact checkedReadGroup3.2.2.2.2.1
  · exact checkedReadGroup3.2.2.2.2.2.1
  · exact checkedReadGroup3.2.2.2.2.2.2.1
  · exact checkedReadGroup3.2.2.2.2.2.2.2.1
  · exact checkedReadGroup3.2.2.2.2.2.2.2.2.1
  · exact checkedReadGroup3.2.2.2.2.2.2.2.2.2.1
  · exact checkedReadGroup3.2.2.2.2.2.2.2.2.2.2.1
  · exact checkedReadGroup3.2.2.2.2.2.2.2.2.2.2.2
  · exact checkedReadGroup4.1
  · exact checkedReadGroup4.2.1
  · exact checkedReadGroup4.2.2.1
  · exact checkedReadGroup4.2.2.2.1
  · exact checkedReadGroup4.2.2.2.2.1
  · exact checkedReadGroup4.2.2.2.2.2.1
  · exact checkedReadGroup4.2.2.2.2.2.2.1
  · exact checkedReadGroup4.2.2.2.2.2.2.2.1
  · exact checkedReadGroup4.2.2.2.2.2.2.2.2.1
  · exact checkedReadGroup4.2.2.2.2.2.2.2.2.2.1
  · exact checkedReadGroup4.2.2.2.2.2.2.2.2.2.2.1
  · exact checkedReadGroup4.2.2.2.2.2.2.2.2.2.2.2
  · exact checkedReadGroup5.1
  · exact checkedReadGroup5.2.1
  · exact checkedReadGroup5.2.2.1
  · exact checkedReadGroup5.2.2.2.1
  · exact checkedReadGroup5.2.2.2.2.1
  · exact checkedReadGroup5.2.2.2.2.2.1
  · exact checkedReadGroup5.2.2.2.2.2.2.1
  · exact checkedReadGroup5.2.2.2.2.2.2.2.1
  · exact checkedReadGroup5.2.2.2.2.2.2.2.2.1
  · exact checkedReadGroup5.2.2.2.2.2.2.2.2.2.1
  · exact checkedReadGroup5.2.2.2.2.2.2.2.2.2.2.1
  · exact checkedReadGroup5.2.2.2.2.2.2.2.2.2.2.2
  · exact checkedReadGroup6.1
  · exact checkedReadGroup6.2.1
  · exact checkedReadGroup6.2.2.1
  · exact checkedReadGroup6.2.2.2.1
  · exact checkedReadGroup6.2.2.2.2.1
  · exact checkedReadGroup6.2.2.2.2.2.1
  · exact checkedReadGroup6.2.2.2.2.2.2.1
  · exact checkedReadGroup6.2.2.2.2.2.2.2.1
  · exact checkedReadGroup6.2.2.2.2.2.2.2.2.1
  · exact checkedReadGroup6.2.2.2.2.2.2.2.2.2.1
  · exact checkedReadGroup6.2.2.2.2.2.2.2.2.2.2.1
  · exact checkedReadGroup6.2.2.2.2.2.2.2.2.2.2.2
  · exact checkedReadGroup7.1
  · exact checkedReadGroup7.2.1
  · exact checkedReadGroup7.2.2.1
  · exact checkedReadGroup7.2.2.2.1
  · exact checkedReadGroup7.2.2.2.2.1
  · exact checkedReadGroup7.2.2.2.2.2.1
  · exact checkedReadGroup7.2.2.2.2.2.2.1
  · exact checkedReadGroup7.2.2.2.2.2.2.2.1
  · exact checkedReadGroup7.2.2.2.2.2.2.2.2.1
  · exact checkedReadGroup7.2.2.2.2.2.2.2.2.2.1
  · exact checkedReadGroup7.2.2.2.2.2.2.2.2.2.2.1
  · exact checkedReadGroup7.2.2.2.2.2.2.2.2.2.2.2
  · exact checkedReadGroup8.1
  · exact checkedReadGroup8.2.1
  · exact checkedReadGroup8.2.2.1
  · exact checkedReadGroup8.2.2.2.1
  · exact checkedReadGroup8.2.2.2.2.1
  · exact checkedReadGroup8.2.2.2.2.2.1
  · exact checkedReadGroup8.2.2.2.2.2.2.1
  · exact checkedReadGroup8.2.2.2.2.2.2.2.1
  · exact checkedReadGroup8.2.2.2.2.2.2.2.2.1
  · exact checkedReadGroup8.2.2.2.2.2.2.2.2.2.1
  · exact checkedReadGroup8.2.2.2.2.2.2.2.2.2.2.1
  · exact checkedReadGroup8.2.2.2.2.2.2.2.2.2.2.2
  · exact checkedReadGroup9.1
  · exact checkedReadGroup9.2.1
  · exact checkedReadGroup9.2.2.1
  · exact checkedReadGroup9.2.2.2.1
  · exact checkedReadGroup9.2.2.2.2.1
  · exact checkedReadGroup9.2.2.2.2.2.1
  · exact checkedReadGroup9.2.2.2.2.2.2.1
  · exact checkedReadGroup9.2.2.2.2.2.2.2.1
  · exact checkedReadGroup9.2.2.2.2.2.2.2.2.1
  · exact checkedReadGroup9.2.2.2.2.2.2.2.2.2.1
  · exact checkedReadGroup9.2.2.2.2.2.2.2.2.2.2.1
  · exact checkedReadGroup9.2.2.2.2.2.2.2.2.2.2.2
  · exact checkedReadGroup10.1
  · exact checkedReadGroup10.2.1
  · exact checkedReadGroup10.2.2.1
  · exact checkedReadGroup10.2.2.2.1
  · exact checkedReadGroup10.2.2.2.2.1
  · exact checkedReadGroup10.2.2.2.2.2
end OddMobius.Packed

namespace OddMobius.Packed
open Table
def expected := reports
def boundaryPage : ℕ → ℕ
  | 0 => 0xa98f42b400a953c53384a924603daaa8ef8beee7a924603daaa8ef8beee7a94cb62a57a91a89c4c2a94cb62a57a91a89c4c2a8bdebb836a89446508da8bdebb836a89446508da8e0f31beba8bd673e7ea8e0f31beba8bd673e7ea8985cd9c8a87a28d34ba8985cd9c8a87a28d34ba948493a48a9389976d9a948493a48a9389976d9a8fbf4ddd0a8f3ed8f2aa8fbf4ddd0a8f3ed8f2aa96299cadba96294f8d8a9b0bc81fda91175b4f2a966b9c2a2a8d1163db5a966b9c2a2a8d1163db5a914ecef83a88aaa7e81a914ecef83a88aaa7e81a98b6b0aaaa90eedf140a98b6b0aaaa90eedf140a8a595ed97a83cce187aa8a595ed97a83cce187aa8f64074cba89b3a625fa8f64074cba89b3a625fa9a3b80c79a967ec7153a9a3b80c79a967ec7153a8ff22661aa8e6778084a8ff22661aa8e6778084a8f9442656a8f9404e3c
  | 1 => 0xa8f027ff23a8e4750b1ba90e6a58fba9041bd5e7a90e6a58fba9041bd5e7a8fc97c4eea8f33f001ea8fc97c4eea8f33f001ea922a6d37fa91b84b4d3a922a6d37fa91b84b4d3a90c267a9ca90666022ca90c267a9ca90666022ca8e81e5623a8e39b0fb9a8e81e5623a8e39b0fb9a91eb4e25aa91c05db2da91eb4e25aa91c05db2da91b6ffd49a91996504ea91b6ffd49a91996504ea8e046ac96a8e040f4fba90a87050ca8b7a4f377a90c682763a8bc1b5fe4a90c682763a8bc1b5fe4a9102ef38aa8c1830e4ea9102ef38aa8c1830e4ea92cd3fc81a8e011d365a92cd3fc81a8e011d365a9404beb74a8f582f64aa9404beb74a8f582f64aa8f5e1edf3a8ae1394c3a8f5e1edf3a8ae1394c3a906cc2837a8c2d5915ba906cc2837a8c2d5915ba8ff4d6706a8bd185db4a8ff4d6706a8bd185db4a98f42b400a953c53384
  | 2 => 0xa91de98a2fa902b4548ba8fd0af22aa8e2ab3248a8fd0af22aa8e2ab3248a8f1b3745da8d817889aa8f1b3745da8d817889aa8f6691817a8dd67724fa8f6691817a8dd67724fa8f5a2169ca8dd273fd8a8f5a2169ca8dd273fd8a9228294caa90b22ccf7a9228294caa90b22ccf7a90bc5f7b9a8f577fbe2a90bc5f7b9a8f577fbe2a91a4c9317a904ab9d75a91a4c9317a904ab9d75a8fdc0d736a8e8de60caa8fdc0d736a8e8de60caa9022f5b8da8eddffe3da9022f5b8da8eddffe3da8e193459aa8ce65eec7a8e193459aa8ce65eec7a8ee9e2b4ea8dc4abd9ba8ee9e2b4ea8dc4abd9ba905a68369a8f42dfb3aa905a68369a8f42dfb3aa9217c9c98a911054e5da9217c9c98a911054e5da94386c8e3a9349f5599a94386c8e3a9349f5599a8fcab82ffa8efbfebc4a8fcab82ffa8efbfebc4a8f027ff23a8e4750b1b
  | 3 => 0xa91a36bd10a91692fc66a911f36aeaa90e87ca09a911f36aeaa90e87ca09a8fb57f228a8f84f10d8a8fb57f228a8f84f10d8a8f6028a7ea8f36e120fa8f6028a7ea8f36e120fa8f0c6dd17a8ee8554a8a8f0c6dd17a8ee8554a8a9004759c5a8fe7dfa4ca9004759c5a8fe7dfa4ca920d0c52da91fbe071da920d0c52da91fbe071da90c6e7dbca90bcfffaea90c6e7dbca90bcfffaea8f0c10b44a8f0baa5b3a9004afb54a8e0bb98caa8fab315bfa8db85c020a8fab315bfa8db85c020a8fa1ca331a8db534f61a8fa1ca331a8db534f61a8f611d77da8d7a61154a8f611d77da8d7a61154a8f93229f3a8db381d04a8f93229f3a8db381d04a911f6dc87a8f4933a07a911f6dc87a8f4933a07a92be9b766a90f5af1fea92be9b766a90f5af1fea91fceb38ca903dbe7c3a91fceb38ca903dbe7c3a91de98a2fa902b4548b
  | 4 => 0xa90e6be4ada90614ee18a8f83c986ba8f042cb76a8f83c986ba8f042cb76a90608118fa8fe62d594a90608118fa8fe62d594a8f49fe277a8ed3b88c5a8f49fe277a8ed3b88c5a8f3377f66a8ec2be7c2a8f3377f66a8ec2be7c2a8ff53a96ca8f890a54ca8ff53a96ca8f890a54ca90b2ce287a904a17c98a90b2ce287a904a17c98a91139fab3a90ae7bef5a91139fab3a90ae7bef5a911e4a7fca90bbbee21a911e4a7fca90bbbee21a9081f1ff8a9022c07e4a9081f1ff8a9022c07e4a8f9735dc0a8f3cd044da8f9735dc0a8f3cd044da8f9b4285ba8f44f9ee7a8f9b4285ba8f44f9ee7a907189f47a902033a60a907189f47a902033a60a8ecb1b0e4a8e80727e9a8ecb1b0e4a8e80727e9a8fc19c248a8f7be7c86a8fc19c248a8f7be7c86a8f417fd8ba8efec5abda8f417fd8ba8efec5abda91a36bd10a91692fc66
  | 5 => 0xa901acb830a8f57b0403a8fa486d4da8ee3d00aaa8fa486d4da8ee3d00aaa9004529b0a8f463d6d9a9004529b0a8f463d6d9a90479616ca8f8ba6acca90479616ca8f8ba6acca91857cb29a90cdc7904a91857cb29a90cdc7904a8f721a83ea8ec06e232a8f721a83ea8ec06e232a8fd03a145a8f22581a8a8fd03a145a8f22581a8a905e0b1b3a8fb2ca043a905e0b1b3a8fb2ca043a8f784aa84a8ed149001a8f784aa84a8ed149001a90cbbdb33a902988672a90cbbdb33a902988672a90a508676a900596017a90a508676a900596017a907cbb367a8fe027a6aa907cbb367a8fe027a6aa8fd0a2b29a8f364dd4ca8fd0a2b29a8f364dd4ca91aa05c85a9115a4908a91aa05c85a9115a4908a8fa89b1f7a8f1c0a79da8fa89b1f7a8f1c0a79da8fe864259a8f5f0c413a8fe864259a8f5f0c413a90e6be4ada90614ee18
  | 6 => 0xa919833f27a90aa13d6ca90ac7b9b8a8fc1b0f1ea90ac7b9b8a8fc1b0f1ea8ff70b484a8f0f5c50ca8ff70b484a8f0f5c50ca8fc34a2d6a8edd0cfe6a8fc34a2d6a8edd0cfe6a8ff5e3ea0a8f120cabca8ff5e3ea0a8f120cabca8f838715fa8ea169e91a8f838715fa8ea169e91a8ff4af440a8f14805a6a8ff4af440a8f14805a6a8fbb84fbfa8edd5d003a8fbb84fbfa8edd5d003a9015e3d87a8f3a968fca9015e3d87a8f3a968fca9105897d9a902cdb57ba9105897d9a902cdb57ba90ed36396a9017f5b2ea90ed36396a9017f5b2ea906d11fd4a8f99c5c1da906d11fd4a8f99c5c1da907e645d2a8faca5518a907e645d2a8faca5518a917dc3a2da90b050d4ea917dc3a2da90b050d4ea90551eb96a8f8b52abea90551eb96a8f8b52abea8fb2ba2cca8eebacdb0a8fb2ba2cca8eebacdb0a901acb830a8f57b0403
  | 7 => 0xa90721de63a9062ed789a9008a56a5a8ffb4c0dea9008a56a5a8ffb4c0dea90300b425a9024548a3a90300b425a9024548a3a8f0c78ce7a8f03d6617a8f0c78ce7a8f03d6617a8eb79e3b7a8eb0b0d60a8eb79e3b7a8eb0b0d60a8eeeccabfa8ee9ad838a8eeeccabfa8ee9ad838a8f3f6826fa8f3c50aeda8f3f6826fa8f3c50aeda8f9558f35a8f93b97baa8f9558f35a8f93b97baa8fc57751ca8fc50434ca904279313a8f45b2564a90eeb7c92a8ff404007a90eeb7c92a8ff404007a912988e25a902ff79aea912988e25a902ff79aea90880f820a8f90816aba90880f820a8f90816aba907af8773a8f85a51f8a907af8773a8f85a51f8a908c00281a8f982612aa908c00281a8f982612aa903fcc904a8f4d384d5a903fcc904a8f4d384d5a904ae565ca8f59c7299a904ae565ca8f59c7299a919833f27a90aa13d6c
  | 8 => 0xa913031baea910a85ed2a910abbe16a90e63e240a910abbe16a90e63e240a9123f9ffaa910090905a9123f9ffaa910090905a90ed38856a90caab1d5a90ed38856a90caab1d5a905226f72a90310b3eba905226f72a90310b3eba8fd6027a4a8fb660f70a8fd6027a4a8fb660f70a8f4b20df2a8f2caa8eca8f4b20df2a8f2caa8eca8eccb4efaa8eafa8d00a8eccb4efaa8eafa8d00a8ec01d686a8ea47815fa8ec01d686a8ea47815fa8f1b546aaa8f00d8322a8f1b546aaa8f00d8322a8f6adabf4a8f5177d07a8f6adabf4a8f5177d07a8fde0d40aa8fc62a60fa8fde0d40aa8fc62a60fa9049c49b9a9033c6cd2a9049c49b9a9033c6cd2a914bbcab3a9137f98bea914bbcab3a9137f98bea90b171806a909f9cfdca90b171806a909f9cfdca908ca8345a907c53f76a908ca8345a907c53f76a90721de63a9062ed789
  | 9 => 0xa907f606dfa904595322a90aad644da9071d5a3ea90aad644da9071d5a3ea90438cbeca900bbca3da90438cbeca900bbca3da902828f7aa8ff1058faa902828f7aa8ff1058faa908ef0d78a9058ca830a908ef0d78a9058ca830a8fea02a06a8fb57b612a8fea02a06a8fb57b612a8fdb48717a8fa7b11daa8fdb48717a8fa7b11daa8ff24a988a8fbf579aaa8ff24a988a8fbf579aaa9034bb4d1a9002bb01aa9034bb4d1a9002bb01aa8ff93c74ba8fc815562a8ff93c74ba8fc815562a8fc088651a8f90688a4a8fc088651a8f90688a4a8fceaafeba8f9f5b7c2a8fceaafeba8f9f5b7c2a8ea59be20a8e78481eea8ea59be20a8e78481eea8f4eba0daa8f23c7c21a8f4eba0daa8f23c7c21a906220ea0a903917cd6a906220ea0a903917cd6a905a785b9a9032c1ff0a905a785b9a9032c1ff0a913031baea910a85ed2
  | 10 => 0xa909f71751a90518a417a910e1ec80a90c190390a910e1ec80a90c190390a9125b599fa90d9e6ff1a9125b599fa90d9e6ff1a9007ee053a8fbe64fe1a9007ee053a8fbe64fe1a8fe4099e4a8f9b5c110a8fe4099e4a8f9b5c110a8faed49daa8f66d228aa8faed49daa8f66d228aa8fc13b602a8f7a1669ea8fc13b602a8f7a1669ea902267a7da8fdc83aeda902267a7da8fdc83aeda90dddff64a90998f5dba90dddff64a90998f5dba90456a0a0a900271864a90456a0a0a900271864a8f332798ba8ef1f64b4a8f332798ba8ef1f64b4a902d613aca8fedda469a902d613aca8fedda469a8f51c93b4a8f13cb52ca8f51c93b4a8f13cb52ca8fcd143c9a8f9017f80a8fcd143c9a8f9017f80a903f7509aa900378b0ea903f7509aa900378b0ea904b45589a90104f354a904b45589a90104f354a907f606dfa904595322
  | 11 => 0xa8fb81dc27a8f5d17f9da903c15a8ea8fe1ff35fa903c15a8ea8fe1ff35fa908357faca9029eb7e3a908357faca9029eb7e3a9079cc956a902162301a9079cc956a902162301a90700d163a901822179a90700d163a901822179a9055a7424a8ffe63cd8a9055a7424a8ffe63cd8a90691e1e9a9012907dca90691e1e9a9012907dca9045573dea8fef86b37a9045573dea8fef86b37a8fe5b35baa8f90f2056a8fe5b35baa8f90f2056a8ffc929e6a8fa88f8f1a8ffc929e6a8fa88f8f1a8fe1d2f1ea8f8ec803aa8fe1d2f1ea8f8ec803aa8f9c4aa61a8f4a2b1d5a8f9c4aa61a8f4a2b1d5a8f90f6b33a8f3f8c080a8f90f6b33a8f3f8c080a8f51a47d7a8f00e6991a8f51a47d7a8f00e6991a8fa053f48a8f50406cfa8fa053f48a8f50406cfa9067bcebfa9019061c2a9067bcebfa9019061c2a909f71751a90518a417
  | 12 => 0xa90a8aba90a9041d71d9a90de17397a9077cb5a1a90de17397a9077cb5a1a905835f13a8ff31d885a905835f13a8ff31d885a8fe7d6a11a8f83a2ef3a8fe7d6a11a8f83a2ef3a8faa47fb9a8f46cbef9a8faa47fb9a8f46cbef9a90052c0dda8fa24eb77a90052c0dda8fa24eb77a908039e42a901e0a993a908039e42a901e0a993a9040f4e82a8fdf5fd0ca9040f4e82a8fdf5fd0ca8fc818076a8f6743ce2a8fc818076a8f6743ce2a90e3a391fa90843b7c8a90e3a391fa90843b7c8a90730b19da901456e6ba90730b19da901456e6ba9012a9225a8fb478f99a9012a9225a8fb478f99a8faecf689a8f514cef3a8faecf689a8f514cef3a8fb2105e4a8f551624ea8fb2105e4a8f551624ea8fb1c56c2a8f555e5f8a8fb1c56c2a8f555e5f8a8f6f3d7f6a8f13983f4a8f6f3d7f6a8f13983f4a8fb81dc27a8f5d17f9d
  | 13 => 0xa904bc4090a8fdc0cff9a900f8d902a8fa06093aa900f8d902a8fa06093aa8ff2d8018a8f8414050a8ff2d8018a8f8414050a8ffe75a8ba8f9056af7a8ffe75a8ba8f9056af7a8ff9b098da8f8bf69f0a8ff9b098da8f8bf69f0a902f252e8a8fc1da8cfa902f252e8a8fc1da8cfa90790d981a900c71185a90790d981a900c71185a908e0c806a9021fd42ea908e0c806a9021fd42ea903d43686a8fd1ad541a903d43686a8fd1ad541a900da0654a8fa280b67a900da0654a8fa280b67a901260beba8fa7ecdcca901260beba8fa7ecdcca90377569aa8fcd7560ea90377569aa8fcd7560ea901b62b4fa8fb1cc993a901b62b4fa8fb1cc993a8fbee1401a8f55c88f0a8fbee1401a8f55c88f0a8fac5e5b7a8f43cca91a8fac5e5b7a8f43cca91a902d73857a8fc5f2f06a902d73857a8fc5f2f06a90a8aba90a9041d71d9
  | 14 => 0xa90a809ba4a902f57da5a908600618a900dd9a81a908600618a900dd9a81a9086e22f1a900f2e869a9086e22f1a900f2e869a8fcc95e5da8f55c2803a8fcc95e5da8f55c2803a902e92bdea8fb88642da902e92bdea8fb88642da8ff50116aa8f7f816d3a8ff50116aa8f7f816d3a901db1a43a8fa8a4c69a901db1a43a8fa8a4c69a8fe713406a8f727ac01a8fe713406a8f727ac01a901c7d221a8fa865902a901c7d221a8fa865902a90355ed70a8fc19ee63a90355ed70a8fc19ee63a9030b573ea8fbd6a00ba9030b573ea8fbd6a00ba90598be9ea8fe6c4b1da90598be9ea8fe6c4b1da90a17e66fa902f73576a90a17e66fa902f73576a902119cf1a8fafba215a902119cf1a8fafba215a900c76f16a8f9b933ada900c76f16a8f9b933ada9029b6816a8fb93a48ba9029b6816a8fb93a48ba904bc4090a8fdc0cff9
  | 15 => 0xa90319afa4a902d52cb5a906af338aa90673bdf0a906af338aa90673bdf0a9055cd08da905297f58a9055cd08da905297f58a9018a51aba901626fe3a9018a51aba901626fe3a8ff25077ba8ff017980a8ff25077ba8ff017980a8ff38cabea8ff1a6316a8ff38cabea8ff1a6316a9024981faa90233c5b5a9024981faa90233c5b5a8fb658dfca8fb579625a8fb658dfca8fb579625a8fc4c1a6ea8fc441c73a90028f584a8f85e3d50a90213490ea8fa4effd3a90213490ea8fa4effd3a901f585d8a8fa381df4a901f585d8a8fa381df4a903c29474a8fc099561a903c29474a8fc099561a8fe9b6c81a8f6ea1f22a8fe9b6c81a8f6ea1f22a902bd8493a8fb13f9f6a902bd8493a8fb13f9f6a907df28e0a9003d5399a907df28e0a9003d5399a901a2ffc7a8fa091c29a901a2ffc7a8fa091c29a90a809ba4a902f57da5
  | 16 => 0xa8fef877c1a8fe3f0fcba906f46bdea9064718a0a906f46bdea9064718a0a90272896aa901ca7cf3a90272896aa901ca7cf3a8ff977721a8fef4b814a8ff977721a8fef4b814a9032ae2efa902900616a9032ae2efa902900616a8fd14ed1ca8fc823272a8fd14ed1ca8fc823272a8f9666a76a8f8db5f8da8f9666a76a8f8db5f8da8fdf79488a8fd72c717a8fdf79488a8fd72c717a8fd4d9c2ea8fcd1b845a8fd4d9c2ea8fcd1b845a8fc5ead05a8fbe8c198a8fc5ead05a8fbe8c198a901b01deaa901422258a901b01deaa901422258a8fe58848fa8fdf19d7fa8fe58848fa8fdf19d7fa8fc0fb4bda8fbaf1e2da8fc0fb4bda8fbaf1e2da8ff715b12a8ff16e90da8ff715b12a8ff16e90da900cffdb5a9007bc03aa900cffdb5a9007bc03aa8fa8e9551a8fa412482a8fa8e9551a8fa412482a90319afa4a902d52cb5
  | 17 => 0xa8f8f85d83a8f7df00d2a8fd03fa29a8fbf2412da8fd03fa29a8fbf2412da9011e07f3a90010c9dca9011e07f3a90010c9dca8ff5c0d48a8fe53aef8a8ff5c0d48a8fe53aef8a902b4d554a901b120c9a902b4d554a901b120c9a903ef03c0a902ef93faa903ef03c0a902ef93faa9011f7e6da900252137a9011f7e6da900252137a8fe76cb29a8fd807d45a8fe76cb29a8fd807d45a8fec13586a8fdd080b7a8fec13586a8fdd080b7a8f9af1d05a8f8c59c8ba8f9af1d05a8f8c59c8ba9047ed8e2a9039f53eba9047ed8e2a9039f53eba9016ec1d2a90094f172a9016ec1d2a90094f172a902fe348ca90228f57ca902fe348ca90228f57ca8fdfcef20a8fd2fb4b4a8fdfcef20a8fd2fb4b4a8f952888ba8f88de708a8f952888ba8f88de708a8f9024cbca8f842a64ea8f9024cbca8f842a64ea8fef877c1a8fe3f0fcb
  | 18 => 0xa908478c41a906d0a89aa905aeee16a9043ce5a2a905aeee16a9043ce5a2a900406933a8fed3a84aa900406933a8fed3a84aa8feda4c6fa8fd71f80ba8feda4c6fa8fd71f80ba8fe2024c9a8fcbba7d7a8fe2024c9a8fcbba7d7a8fda97af4a8fc486243a8fda97af4a8fc486243a8fcd11070a8fb74f5d3a8fcd11070a8fb74f5d3a8f8cc59c5a8f775fa30a8f8cc59c5a8f775fa30a8fa3b78eba8f8ec12caa8fa3b78eba8f8ec12caa8fca7b5d8a8fb5e74dca8fca7b5d8a8fb5e74dca902234c94a900df6449a902234c94a900df6449a907d32014a90695da41a907d32014a90695da41a90a2c7afba908f5f511a90a2c7afba908f5f511a902347873a9010566afa902347873a9010566afa90359dca1a90230b43ba90359dca1a90230b43ba8f861087ba8f7423aaaa8f861087ba8f7423aaaa8f8f85d83a8f7df00d2
  | 19 => 0xa9012ec8f5a8ff6bb70aa904748f74a902b74289a904748f74a902b74289a90692c709a904d93c3aa90692c709a904d93c3aa902ed8d11a901388914a902ed8d11a901388914a9032c070da9017a5701a9032c070da9017a5701a8fc0fb59ea8fa648fb5a8fc0fb59ea8fa648fb5a900eb2a7fa8ff4539cfa900eb2a7fa8ff4539cfa8fd535989a8fbb311aca8fd535989a8fbb311aca8ffcfd125a8fe3361b2a8ffcfd125a8fe3361b2a8fc6f17fca8fad664a4a8fc6f17fca8fad664a4a8fe80023ea8fcec1c3fa8fe80023ea8fcec1c3fa8fad7add0a8f948ea50a8fad7add0a8f948ea50a8fdc32d12a8fc39624da8fdc32d12a8fc39624da8fef36816a8fd6db695a8fef36816a8fd6db695a904346951a902b51941a904346951a902b51941a9035036d0a901d44726a9035036d0a901d44726a908478c41a906d0a89a
  | 20 => 0xa906270410a9041a32a7a901f3db63a8ffeab5f2a901f3db63a8ffeab5f2a9033016bfa9012c998ea9033016bfa9012c998ea90119cd7ba8ff1a50b2a90119cd7ba8ff1a50b2a8fead9414a8fcb19a2ea8fead9414a8fcb19a2ea902cd4c0ea900d6b5e4a902cd4c0ea900d6b5e4a8ff4ea5fca8fd5d271da8ff4ea5fca8fd5d271da8fec57007a8fcd84bc9a8fec57007a8fcd84bc9a8ff188755a8fd3000aba8ff188755a8fd3000aba8fa99c4f3a8f8b7cabaa8fa99c4f3a8f8b7cabaa8f90594eaa8f726fb98a8f90594eaa8f726fb98a900d5c6afa8fefd5d7aa900d5c6afa8fefd5d7aa8fe1ba964a8fc47a0eba8fe1ba964a8fc47a0eba901ea7219a9001a84e8a901ea7219a9001a84e8a9037b37daa901aeabeea9037b37daa901aeabeea8ff076bb3a8fd3f7cdba8ff076bb3a8fd3f7cdba9012ec8f5a8ff6bb70a
  | 21 => 0xa90abc38ada90869880ca90b14c070a908c4737ba90b14c070a908c4737ba90622b370a903d8c5a9a90622b370a903d8c5a9a903c38f94a9017cd4e4a903c38f94a9017cd4e4a903a68fc6a90162247fa903a68fc6a90162247fa90330bc4ea900f03fc4a90330bc4ea900f03fc4a8fd73a6a5a8fb38413ca8fd73a6a5a8fb38413ca8f8116cb7a8f5dcb5daa8f8116cb7a8f5dcb5daa8fd7ba5e9a8fb4d6b52a8fd7ba5e9a8fb4d6b52a8fec3df25a8fc9a1adba8fec3df25a8fc9a1adba8fc32447fa8fa0c12c1a8fc32447fa8fa0c12c1a8fefdf06ca8fcdacf47a8fefdf06ca8fcdacf47a902a6d852a90087f346a902a6d852a90087f346a901dddeada8ffc4126aa901dddeada8ffc4126aa8ffacaea0a8fd96e9f2a8ffacaea0a8fd96e9f2a8ff59c358a8fd47e362a8ff59c358a8fd47e362a906270410a9041a32a7
  | 22 => 0xa8fe7a861aa8fbea7bc8a8ff4fea73a8fcc2da8ea8ff4fea73a8fcc2da8ea903a684f9a9011c91f2a903a684f9a9011c91f2a9041dca4ba901961580a9041dca4ba901961580a90503820fa9027eb4e7a90503820fa9027eb4e7a905df5620a9035ce40aa905df5620a9035ce40aa9016e92aaa8feefe65ba9016e92aaa8feefe65ba904dea611a9026358aca904dea611a9026358aca902645eeba8ffebcf5ba902645eeba8ffebcf5ba903de52e4a90168b595a903de52e4a90168b595a8f8c30d5fa8f65590d9a8f8c30d5fa8f65590d9a8f903a12da8f699f300a8f903a12da8f699f300a8f91011e4a8f6a9e0a1a8f91011e4a8f6a9e0a1a8f87e9e1ea8f61b219fa8f87e9e1ea8f61b219fa8fbb18686a8f9511ecba8fbb18686a8f9511ecba8fe91d43ea8fc35f2e2a8fe91d43ea8fc35f2e2a90abc38ada90869880c
  | 23 => 0xa900abd62da8fde83be0a901d9f22da8ff19cfd5a901d9f22da8ff19cfd5a9003aa7ada8fd7dcc4ea9003aa7ada8fd7dcc4ea8feec71efa8fc323e4ca8feec71efa8fc323e4ca8fe8e77c8a8fbd5e97ea8fe8e77c8a8fbd5e97ea902271ac5a8ff721cbaa902271ac5a8ff721cbaa90696b5e8a903e613f1a90696b5e8a903e613f1a905763927a902c7b3b6a905763927a902c7b3b6a90373f79ba900c9b9f1a90373f79ba900c9b9f1a901145d0ea8fe6d1acba901145d0ea8fe6d1acba901a5cb79a8ff009b51a901a5cb79a8ff009b51a8ff47df14a8fca62098a8ff47df14a8fca62098a8fc3fcd74a8f9a1eca8a8fc3fcd74a8f9a1eca8a8f9a0058ba8f70559f1a8f9a0058ba8f70559f1a8fd8dafa7a8faf6bd1ea8fd8dafa7a8faf6bd1ea8fe689865a8fbd5439fa8fe689865a8fbd5439fa8fe7a861aa8fbea7bc8
  | 24 => 0xa8ffd305afa8fcda1f3fa9011cfa86a8fe265755a9011cfa86a8fe265755a902520256a8ff5dc6b1a902520256a8ff5dc6b1a8ffa8cdcda8fcb74e34a8ffa8cdcda8fcb74e34a8ff015c91a8fc1267daa8ff015c91a8fc1267daa9055cfeada90272ab9aa9055cfeada90272ab9aa9017b746da8fe94006ba9017b746da8fe94006ba9084f84afa9056d5395a9084f84afa9056d5395a900affca3a8fdd30f04a900affca3a8fdd30f04a901c3d3fda8fee91a8ca901c3d3fda8fee91a8ca8fe5a0128a8fb826573a8fe5a0128a8fb826573a90017ebd1a8fd43ec36a90017ebd1a8fd43ec36a8ff9a3371a8fcc802d7a8ff9a3371a8fcc802d7a900f24787a8fe246e89a900f24787a8fe246e89a900522a42a8fd87a2eca900522a42a8fd87a2eca8fd83abdaa8fabc80b5a8fd83abdaa8fabc80b5a900abd62da8fde83be0
  | 25 => 0xa903d8b6c8a900b285b4a90346744da90022c6c2a90346744da90022c6c2a901f8c620a8fed6ee55a901f8c620a8fed6ee55a903548054a900355e3da903548054a900355e3da8fee55595a8fbcaed20a8fee55595a8fbcaed20a8fc961d6fa8f97f4895a8fc961d6fa8f97f4895a901bc0c52a8fea94bf8a901bc0c52a8fea94bf8a90251f465a8ff422af7a90251f465a8ff422af7a903c1af5ca900b433aca903c1af5ca900b433aca9029f786fa8ff9569c2a9029f786fa8ff9569c2a900968f90a8fd8f85e6a900968f90a8fd8f85e6a9016c8581a8fe676e8fa9016c8581a8fe676e8fa8fe7f9f22a8fb7d5bf0a8fe7f9f22a8fb7d5bf0a8ff70d25ba8fc70f250a8ff70d25ba8fc70f250a900715a0aa8fd73e1a0a900715a0aa8fd73e1a0a8ff4c41f9a8fc50b603a8ff4c41f9a8fc50b603a8ffd305afa8fcda1f3f
  | 26 => 0xa902f58f2ca8ff9fab9aa9014321e1a8fdf0a2efa9014321e1a8fdf0a2efa8fec53c7ba8fb75b73aa8fec53c7ba8fb75b73aa8fd7061c4a8fa232b5fa8fd7061c4a8fa232b5fa90210a38ca8fec6c515a90210a38ca8fec6c515a905b9f3b4a9027367fca905b9f3b4a9027367fca908ccdce1a9058932d3a908ccdce1a9058932d3a905c3e4dea902837b0ca905c3e4dea902837b0ca8fd1f6630a8f9e4c2f4a8fd1f6630a8f9e4c2f4a8ff3806a2a8fbff0173a8ff3806a2a8fbff0173a8fc664feca8f92fd2aba8fc664feca8f92fd2aba8faf309c4a8f7bdfcb7a8faf309c4a8f7bdfcb7a8fe441017a8fb122834a8fe441017a8fb122834a90388e654a9005b470da90388e654a9005b470da90483aeb1a901578865a90483aeb1a901578865a9007a40fba8fd51792aa9007a40fba8fd51792aa903d8b6c8a900b285b4
  | 27 => 0xa900ac67b2a8fd2b619ca903024d35a8ff83b658a903024d35a8ff83b658a903961569a90019f7a8a903961569a90019f7a8a8ff6f43e6a8fbf662fba8ff6f43e6a8fbf662fba8fd04afa3a8f98ea050a8fd04afa3a8f98ea050a8ffcc58f4a8fc5884f2a8ffcc58f4a8fc5884f2a90005b999a8fc9413faa90005b999a8fc9413faa9027ccd05a8ff0d4561a9027ccd05a8ff0d4561a9036db752a900000384a9036db752a900000384a907bdfa0ca90453812ca907bdfa0ca90453812ca9042612b7a900beafcda9042612b7a900beafcda8fe2b664da8fac7aea4a8fe2b664da8fac7aea4a8fd0b961da8f9a9a9d3a8fd0b961da8f9a9a9d3a8fe1e26b1a8fabeb8a8a8fe1e26b1a8fabeb8a8a902ab2ee0a8ff4f6dbda902ab2ee0a8ff4f6dbda9032e9d1aa8ffd63385a9032e9d1aa8ffd63385a902f58f2ca8ff9fab9a
  | 28 => 0xa90217e2b5a8fe6f0658a901d57a45a8fe2f61f3a901d57a45a8fe2f61f3a9054175e6a9019d4934a9054175e6a9019d4934a903466712a8ffa493bea903466712a8ffa493bea8ff3b1838a8fb9c58c9a8ff3b1838a8fb9c58c9a8fd1ba90da8f97f5e56a8fd1ba90da8f97f5e56a90231408aa8fe986547a90231408aa8fe986547a902fdf195a8ff6713efa902fdf195a8ff6713efa8fe7faac0a8faeb895fa8fe7faac0a8faeb895fa8ff9f052ba8fc0c20e5a8ff9f052ba8fc0c20e5a8ff27226fa8fb964944a8ff27226fa8fb964944a901cd2889a8fe3eec9ea901cd2889a8fe3eec9ea9017f1660a8fdf2a367a9017f1660a8fdf2a367a8fdfb875da8fa718237a8fdfb875da8fa718237a90354067da8ffcd4004a90354067da8ffcd4004a9028a5c3fa8ff05a8e6a9028a5c3fa8ff05a8e6a900ac67b2a8fd2b619c
  | 29 => 0xa906b8bc20a902ed9e29a90375f61ba8ffad68eea90375f61ba8ffad68eea900a05241a8fcd9c0d3a900a05241a8fcd9c0d3a9012e8f86a8fd69b60ea9012e8f86a8fd69b60ea901062c66a8fd42bb85a901062c66a8fd42bb85a8ff72589aa8fbb0378ca8ff72589aa8fbb0378ca8fe0605f3a8fa453cc3a8fe0605f3a8fa453cc3a8ff76c311a8fbb7970ba8ff76c311a8fbb7970ba90229999ba8fe6cb600a90229999ba8fe6cb600a90293fc10a8fed90efba90293fc10a8fed90efba90121ba32a8fd690699a90121ba32a8fd690699a904250ff1a9006ea6b4a904250ff1a9006ea6b4a8fe3705c7a8fa844803a8fe3705c7a8fa844803a8fd97b624a8f9e64801a8fd97b624a8f9e64801a8fd02300da8f9522bb3a8fd02300da8f9522bb3a9038f0428a8ffe39045a9038f0428a8ffe39045a90217e2b5a8fe6f0658
  | 30 => 0xa901c25ff4a8fdd58923a906a12cd9a902b7a773a906a12cd9a902b7a773a903c3ec44a8ffdcedf8a903c3ec44a8ffdcedf8a902b743d5a8fed1fa6fa902b743d5a8fed1fa6fa90152cc99a8fd708b33a90152cc99a8fd708b33a901abf0e6a8fdcb66bda901abf0e6a8fdcb66bda902a85281a8fec91f62a902a85281a8fec91f62a8ffdfa703a8fc020c0ca8ffdfa703a8fc020c0ca90371989aa8ff970770a90371989aa8ff970770a8ff6d70f2a8fb9563cea8ff6d70f2a8fb9563cea9011663d7a8fd402c8fa9011663d7a8fd402c8fa8fdfd0dcfa8fa29314ea8fdfd0dcfa8fa29314ea8fd9b7e63a8f9c8e919a8fd9b7e63a8f9c8e919a8ff32eb1ea8fb61c765a8ff32eb1ea8fb61c765a90161f1efa8fd9280c0a90161f1efa8fd9280c0a9039bc2daa8ffcdd853a9039bc2daa8ffcdd853a906b8bc20a902ed9e29
  | 31 => 0xa902cfa39da8fed18631a90009c7e9a8fc0e2331a90009c7e9a8fc0e2331a904e31658a900ea62bca904e31658a900ea62bca902213c06a8fe2b26afa902213c06a8fe2b26afa8fce2553fa8f8ef0927a8fce2553fa8f8ef0927a8fdfc29aca8fa0a00c9a8fdfc29aca8fa0a00c9a8fe7d64e1a8fa8cf5dda8fe7d64e1a8fa8cf5dda8fee5f9b7a8faf7802ca8fee5f9b7a8faf7802ca901c25ff4a8fdd58923
  | _ => 0

def entry (j : ℕ) : Box × Box :=
  let row := boundaryPage (j/16) >>> (160*(j%16))
  let read := fun (k : ℕ) => ((((row >>> (40*k)) % 2^40 : ℕ):ℤ))
  (⟨read 0,read 1⟩,⟨read 2,read 3⟩)
def sector (j : ℕ) : ℕ :=
  if j<8 then 0 else if j<24 then 1 else if j<56 then 2 else if j<120 then 3 else if j<248 then 4 else 5
def restart (j : ℕ) := j=0 ∨ j=8 ∨ j=24 ∨ j=56 ∨ j=120 ∨ j=248
instance (j : ℕ) : Decidable (restart j) := by unfold restart;infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem numeric_bounds : ∀ j : Fin 504,
    conditions (mbase j.val) (sector j.val) (entry j.val).1 (entry j.val).2 (statAt expected j.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem matches_next : ∀ j : Fin 503, restart (j.val+1) ∨ (entry (j.val+1)).1=(entry j.val).2 := by decide +kernel
theorem initial0 : holds (entry 0).1 (roundedModel certified (mbase 0)) := by
  have h := dots_fits 8192 8192
  rw [certified_eq,dot8192] at h
  obtain ⟨hl,hu⟩ := h
  obtain ⟨pl,pu⟩ := rounding8192 (n:=8192) (by decide)
  change (797955558494319921136649:ℝ) ≤ model 8192 8192 * 1099511627776^2 at hl
  change model 8192 8192 * 1099511627776^2 ≤ (797955719102594390748855:ℝ) at hu
  change 0 ≤ model 8192 8192 * 1099511627776 - roundedModel certified 8192 at pl
  change model 8192 8192 * 1099511627776 - roundedModel certified 8192 ≤ 105856 at pu
  have e : (entry 0).1 = ⟨725736246844,725736498774⟩ := by decide +kernel
  rw [e]
  change (725736246844:ℝ) ≤ roundedModel certified 8192 ∧ roundedModel certified 8192 ≤ (725736498774:ℝ)
  constructor <;> linarith only [pl,pu,hl,hu]
theorem initial8 : holds (entry 8).1 (roundedModel certified (mbase 8)) := by
  have h := dots_fits 8192 16384
  rw [certified_eq,dot16384] at h
  obtain ⟨hl,hu⟩ := h
  obtain ⟨pl,pu⟩ := rounding8192 (n:=16384) (by decide)
  change (799898567481969639709760:ℝ) ≤ model 8192 16384 * 1099511627776^2 at hl
  change model 8192 16384 * 1099511627776^2 ≤ (799898798433863919030217:ℝ) at hu
  change 0 ≤ model 8192 16384 * 1099511627776 - roundedModel certified 16384 at pl
  change model 8192 16384 * 1099511627776 - roundedModel certified 16384 ≤ 105856 at pu
  have e : (entry 8).1 = ⟨727503403224,727503719131⟩ := by decide +kernel
  rw [e]
  change (727503403224:ℝ) ≤ roundedModel certified 16384 ∧ roundedModel certified 16384 ≤ (727503719131:ℝ)
  constructor <;> linarith only [pl,pu,hl,hu]
theorem initial24 : holds (entry 24).1 (roundedModel certified (mbase 24)) := by
  have h := dots_fits 8192 32768
  rw [certified_eq,dot32768] at h
  obtain ⟨hl,hu⟩ := h
  obtain ⟨pl,pu⟩ := rounding8192 (n:=32768) (by decide)
  change (797494436827287519913294:ℝ) ≤ model 8192 32768 * 1099511627776^2 at hl
  change model 8192 32768 * 1099511627776^2 ≤ (797494732404222639857272:ℝ) at hu
  change 0 ≤ model 8192 32768 * 1099511627776 - roundedModel certified 32768 at pl
  change model 8192 32768 * 1099511627776 - roundedModel certified 32768 ≤ 105856 at pu
  have e : (entry 24).1 = ⟨725316859131,725317233814⟩ := by decide +kernel
  rw [e]
  change (725316859131:ℝ) ≤ roundedModel certified 32768 ∧ roundedModel certified 32768 ≤ (725317233814:ℝ)
  constructor <;> linarith only [pl,pu,hl,hu]
theorem initial56 : holds (entry 56).1 (roundedModel certified (mbase 56)) := by
  have h := dots_fits 8192 65536
  rw [certified_eq,dot65536] at h
  obtain ⟨hl,hu⟩ := h
  obtain ⟨pl,pu⟩ := rounding8192 (n:=65536) (by decide)
  change (797798353442418166306835:ℝ) ≤ model 8192 65536 * 1099511627776^2 at hl
  change model 8192 65536 * 1099511627776^2 ≤ (797798697986385908528800:ℝ) at hu
  change 0 ≤ model 8192 65536 * 1099511627776 - roundedModel certified 65536 at pl
  change model 8192 65536 * 1099511627776 - roundedModel certified 65536 ≤ 105856 at pu
  have e : (entry 56).1 = ⟨725593269683,725593688900⟩ := by decide +kernel
  rw [e]
  change (725593269683:ℝ) ≤ roundedModel certified 65536 ∧ roundedModel certified 65536 ≤ (725593688900:ℝ)
  constructor <;> linarith only [pl,pu,hl,hu]
theorem initial120 : holds (entry 120).1 (roundedModel certified (mbase 120)) := by
  have h := dots_fits 8192 131072
  rw [certified_eq,dot131072] at h
  obtain ⟨hl,hu⟩ := h
  obtain ⟨pl,pu⟩ := rounding8192 (n:=131072) (by decide)
  change (798012048568947411297502:ℝ) ≤ model 8192 131072 * 1099511627776^2 at hl
  change model 8192 131072 * 1099511627776^2 ≤ (798012450602301019570476:ℝ) at hu
  change 0 ≤ model 8192 131072 * 1099511627776 - roundedModel certified 131072 at pl
  change model 8192 131072 * 1099511627776 - roundedModel certified 131072 ≤ 105856 at pu
  have e : (entry 120).1 = ⟨725787624268,725788095772⟩ := by decide +kernel
  rw [e]
  change (725787624268:ℝ) ≤ roundedModel certified 131072 ∧ roundedModel certified 131072 ≤ (725788095772:ℝ)
  constructor <;> linarith only [pl,pu,hl,hu]
theorem initial248 : holds (entry 248).1 (roundedModel certified (mbase 248)) := by
  have h := dots_fits 8192 262144
  rw [certified_eq,dot262144] at h
  obtain ⟨hl,hu⟩ := h
  obtain ⟨pl,pu⟩ := rounding8192 (n:=262144) (by decide)
  change (798011172943461503859004:ℝ) ≤ model 8192 262144 * 1099511627776^2 at hl
  change model 8192 262144 * 1099511627776^2 ≤ (798011632444633513026527:ℝ) at hu
  change 0 ≤ model 8192 262144 * 1099511627776 - roundedModel certified 262144 at pl
  change model 8192 262144 * 1099511627776 - roundedModel certified 262144 ≤ 105856 at pu
  have e : (entry 248).1 = ⟨725786827891,725787351662⟩ := by decide +kernel
  rw [e]
  change (725786827891:ℝ) ≤ roundedModel certified 262144 ∧ roundedModel certified 262144 ≤ (725787351662:ℝ)
  constructor <;> linarith only [pl,pu,hl,hu]
theorem start_at (j : ℕ) (hj : restart j) : holds (entry j).1 (roundedModel certified (mbase j)) := by
  rcases hj with h|h|h|h|h|h <;> subst j
  · exact initial0
  · exact initial8
  · exact initial24
  · exact initial56
  · exact initial120
  · exact initial248
end OddMobius.Packed

namespace OddMobius
noncomputable section
open Finset

def oddTail (m : ℕ) := (Ioc (m/2) m).filter (fun k => Odd k ∧ 1 < k)

theorem odd_card (m : ℕ) :
    (oddTail m).card ≤ (m+1)/2 - (m/2+1)/2 := by
  rw [← Nat.card_Ioc]
  apply card_le_card_of_injOn (f:=fun k => (k+1)/2)
  · intro k hk
    obtain ⟨hi,ho,_⟩ := mem_filter.mp hk
    obtain ⟨l,u⟩ := mem_Ioc.mp hi
    rw [Nat.odd_iff] at ho
    change (k+1)/2 ∈ Ioc ((m/2+1)/2) ((m+1)/2)
    apply mem_Ioc.mpr
    omega
  · intro i hi j hj h
    obtain ⟨_,hoi,_⟩ := mem_filter.mp hi
    obtain ⟨_,hoj,_⟩ := mem_filter.mp hj
    rw [Nat.odd_iff] at hoi hoj
    change (i+1)/2=(j+1)/2 at h
    omega

set_option maxRecDepth 2048 in
theorem odd_tiny : ∀ m : Fin 32, (∑ k ∈ oddTail m.val, (k:ℚ)⁻¹) ≤ 8/15 := by decide +kernel

theorem odd_mass (m : ℕ) : (∑ k ∈ oddTail m, (k:ℝ)⁻¹) ≤ 8/15 := by
  rcases lt_or_ge m 32 with h|h
  · have hh : (∑ k ∈ oddTail m,(k:ℚ)⁻¹) ≤ (8/15:ℚ) := odd_tiny ⟨m,h⟩
    have hr : ((∑ k ∈ oddTail m,(k:ℚ)⁻¹ : ℚ):ℝ) ≤ ((8/15:ℚ):ℝ) := by exact_mod_cast hh
    simpa using hr
  have hcard := odd_card m
  have he : 15*(oddTail m).card ≤ 8*(m/2+1) := by omega
  have hd : (0:ℝ)< (m/2+1:ℕ) := by positivity
  calc
    _ ≤ ∑ _k ∈ oddTail m, ((m/2+1:ℕ):ℝ)⁻¹ := by
      apply sum_le_sum
      intro k hk
      exact inv_anti₀ hd (by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hk).1).1)
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul,← div_eq_mul_inv]
      rw [div_le_div_iff₀ hd (by norm_num)]
      exact_mod_cast (by simpa [Nat.mul_comm] using he : (oddTail m).card*15 ≤ 8*(m/2+1))

theorem odd_band_abs (R : ℕ → ℝ) (b : ℕ → ℝ) (x Y t : ℕ)
    (hb : ∀ i < t, 0 ≤ b i)
    (bound : ∀ i < t, ∀ k ∈ oddTail (x/(Y*2^i)), |R (x/k)| ≤ b i) :
    let w := fun k => if 1 < k then inverseWeight k * R (x/k) else 0
    |∑ k ∈ Icc 1 (x/Y), w k| ≤
      (8/15:ℝ)*(∑ i ∈ range t,b i) + |∑ k ∈ Icc 1 (x/(Y*2^t)),w k| := by
  dsimp only
  induction t with
  | zero => simp
  | succ t ih =>
    specialize ih (fun i hi => hb _ (by omega)) (fun i hi => bound _ (by omega))
    let m := x/(Y*2^t)
    let w := fun k => if 1<k then inverseWeight k * R (x/k) else 0
    have hm : x/(Y*2^(t+1)) = m/2 := by simp [m,pow_succ,Nat.mul_assoc,Nat.div_div_eq_div_mul]
    have hsum : (∑ k ∈ Ioc (m/2) m, w k) = ∑ k ∈ oddTail m,w k := by
      symm
      apply sum_subset (filter_subset ..)
      intro k hk hn
      by_cases hk1 : 1 < k
      · have hodd : ¬Odd k := fun ho => hn (mem_filter.mpr ⟨hk,ho,hk1⟩)
        simp [w,hk1,inverseWeight,oddInv,hodd]
      · simp [w,hk1]
    have hone : |∑ k ∈ Ioc (m/2) m,w k| ≤ b t*(8/15) := calc
      _ = _ := congrArg abs hsum
      _ ≤ ∑ k ∈ oddTail m,|w k| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ oddTail m,b t*(k:ℝ)⁻¹ := by
        apply sum_le_sum
        intro k hk
        obtain ⟨_,ho,hk1⟩ := mem_filter.mp hk
        have hmu : |(ArithmeticFunction.moebius k:ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=k)
        simp only [w,if_pos hk1,inverseWeight,oddInv,if_pos ho,abs_mul,abs_inv,abs_of_nonneg (show (0:ℝ) ≤ k by positivity)]
        have he := mul_le_mul_of_nonneg_right hmu (inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) k))
        rw [one_mul] at he
        grw [he,bound t (by omega) k hk]
        ring_nf <;> rfl
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (odd_mass m) (hb t (by omega))
    have hh := abs_add_le (∑ k ∈ Icc 1 (m/2),w k) (∑ k ∈ Ioc (m/2) m,w k)
    rw [← sum_split w (Nat.div_le_self _ 2)] at hh
    change |∑ k ∈ Icc 1 (x/Y),w k| ≤ _ + |∑ k ∈ Icc 1 m,w k| at ih
    rw [hm,sum_range_succ]
    change |∑ k ∈ Icc 1 (x/Y),w k| ≤ _ + |∑ k ∈ Icc 1 (m/2),w k|
    linarith

end
end OddMobius

namespace OddMobius
noncomputable section
open Finset ArithmeticFunction
theorem band_index (Y z t : ℕ) (hl : Y ≤ z) (hu : z < Y*2^t) :
    ∃ i < t, Y*2^i ≤ z ∧ z < Y*2^(i+1) := by
  induction t with
  | zero => simp at hu; omega
  | succ t ih =>
    by_cases h : z < Y*2^t
    · obtain ⟨i,hi,ls,us⟩ := ih h
      exact ⟨i,by omega,ls,us⟩
    · exact ⟨t,by omega,by omega,hu⟩

theorem original_of_odd_bands (Y x t : ℕ) (hY : 0 < Y) (hxy : Y < x) (hstop : x < Y*2^t)
    (b : ℕ → ℝ) (M : ℝ) (hb : ∀ i < t, 0 ≤ b i) (hle : ∀ i < t, b i ≤ M)
    (bounds : ∀ i < t, ∀ z, Y*2^i ≤ z → z < Y*2^(i+1) → z ≤ x → |residual Y z| ≤ b i) :
    partialSum f x ≤ M + (8/15 : ℝ)*(∑ i ∈ range t,b i) := by
  have hx := hY.trans hxy
  let w := fun k => inverseWeight k * residual Y (x/k)
  have hsum : partialSum f x = ∑ k ∈ Icc 1 (x/Y),w k := by
    have hi := residual_formula (partialSum (truncated Y)) hx
    rw [truncate_large Y x hxy,sub_zero] at hi
    rw [hi]
    simp_rw [← model_transform]
    change (∑ k ∈ Icc 1 x,w k) = _
    symm
    apply sum_subset (fun k hk => mem_Icc.mpr ⟨(mem_Icc.mp hk).1,(mem_Icc.mp hk).2.trans (Nat.div_le_self _ _)⟩)
    intro k hk hn
    have hk0 := (mem_Icc.mp hk).1
    have hgt : x/Y < k := by simp_all
    have hsm : x/k < Y := by
      by_contra! hh
      apply hgt.not_ge
      exact (Nat.le_div_iff_mul_le hY).mpr (by simpa [mul_comm] using (Nat.le_div_iff_mul_le hk0).mp hh)
    simp [w,residual_vanish Y _ hsm.le]
  let V := fun k => if 1 < k then w k else 0
  have hs : (∑ k ∈ Icc 1 (x/Y),w k) = residual Y x + ∑ k ∈ Icc 1 (x/Y),V k := by
    have hpos : 1 ≤ x/Y := (Nat.le_div_iff_mul_le hY).mpr (by simpa using hxy.le)
    have flip : (∑ k ∈ Icc 1 (x/Y),w k) =
        ∑ k ∈ Icc 1 (x/Y),((if k=1 then residual Y x else 0) + V k) := by
      apply sum_congr rfl
      intro k hk
      have hp := (mem_Icc.mp hk).1
      by_cases h : k=1
      · subst k; simp [V,w,inverseWeight,oddInv]
      · simp [V,h,show 1<k by omega]
    rw [flip,sum_add_distrib]
    simp [hpos]
  have d := odd_band_abs (residual Y) b x Y t hb (by
    intro i hi k hk
    obtain ⟨lo,up⟩ := dyadic_quotient (Nat.mul_pos hY (pow_pos (by decide) _)) (mem_filter.mp hk).1
    exact bounds i hi (x/k) lo (by simpa [pow_succ,Nat.mul_assoc] using up) (Nat.div_le_self _ _))
  have tail : |∑ k ∈ Icc 1 (x/Y),V k| ≤ (8/15:ℝ)*(∑ i ∈ range t,b i) := by
    simpa [V,w,Nat.div_eq_of_lt hstop] using d
  obtain ⟨i,hi,hl,hu⟩ := band_index Y x t hxy.le hstop
  rw [hsum,hs]
  exact add_le_add ((le_abs_self _).trans ((bounds i hi x hl hu le_rfl).trans (hle i hi)))
    ((le_abs_self _).trans tail)
end
end OddMobius

namespace OddMobius.Packed
open Table Finset
def covered := ∀ i : Fin 126, batch certified (8192+4096*i.val)=expected i.val

theorem local_flow (h : covered) (j : ℕ) (hj : j < 504)
    (hs : holds (entry j).1 (roundedModel certified (mbase j))) :
    holds (entry j).2 (roundedModel certified (mbase j+1024)) ∧
    ∀ t ≤ 1024, |residual 8192 (mbase j+t)| ≤ bandLimit (sector j) := by
  apply window_bounds _ _ _ _ _ cert_valid (by unfold mbase;omega) (by unfold mbase;omega)
    (reported_genuine expected h j hj) (numeric_bounds ⟨j,hj⟩) hs

theorem anchors (h : covered) (j : ℕ) (hj : j < 504) :
    holds (entry j).1 (roundedModel certified (mbase j)) := by
  induction j with
  | zero => exact initial0
  | succ j ih =>
    obtain hr|he := matches_next ⟨j,by omega⟩
    · exact start_at _ hr
    · change (entry (j+1)).1=(entry j).2 at he
      rw [he,show mbase (j+1)=mbase j+1024 by unfold mbase;omega]
      exact (local_flow h j (by omega) (ih (by omega))).1

theorem section_index (i z : ℕ) (hi : i < 6) (lo : 8192*2^i ≤ z) (hu : z < 8192*2^(i+1)) :
    let j := (z-8192)/1024
    j < 504 ∧ sector j=i ∧ mbase j ≤ z ∧ z ≤ mbase j+1024 := by
  dsimp only
  interval_cases i <;> norm_num at lo hu <;> unfold sector mbase <;> split_ifs <;> omega

theorem all_bands (h : covered) (i z : ℕ) (hi : i < 16)
    (lo : 8192*2^i ≤ z) (hu : z < 8192*2^(i+1)) (hz : z ≤ 536870912) :
    |residual 8192 z| ≤ bandLimit i := by
  rcases lt_or_ge i 6 with he|he
  · let j := (z-8192)/1024
    obtain ⟨hj,eq,hl,hh⟩ := section_index i z he lo hu
    have hlocal := (local_flow h j hj (anchors h j hj)).2 (z-mbase j) (by dsimp [j] at *; omega)
    rw [Nat.add_sub_of_le hl,eq] at hlocal
    exact hlocal
  · exact far_band i z hi he lo hz

theorem greatest_band (i : Fin 16) : micros i.val ≤ 5904 := by fin_cases i <;> decide
theorem micros_sum : ∑ i ∈ range 16,micros i=33555 := by decide +kernel

theorem large_strict (h : covered) (x : ℕ) (ho : 8192 < x) (hu : x < 536870912) :
    partialSum f x ≤ 119/5000 := by
  have hb : ∀ i < 16,0 ≤ bandLimit i := by intro i _; unfold bandLimit;positivity
  have htop : ∀ i < 16,bandLimit i ≤ 5904/1000000 := by
    intro i hi
    unfold bandLimit
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact_mod_cast greatest_band ⟨i,hi⟩
  have hh := original_of_odd_bands 8192 x 16 (by decide) ho (by norm_num;omega) _ _ hb htop
    (fun i hi z lo up hz => all_bands h i z hi lo up (by omega))
  apply hh.trans
  simp only [bandLimit,← sum_div]
  have hs:=congrArg (fun n:ℕ => (n:ℝ)) micros_sum
  push_cast at hs
  rw [hs]
  norm_num
end OddMobius.Packed

namespace OddMobius
open Finset

/-- Starting from the supplied sum at start, test the next length prefixes. -/
def tightCheck (start : ℕ) : ℕ → ℤ → Bool
  | 0, _ => true
  | len+1, upper =>
    let n := start+1
    let upper' := upper+(Box.round (row n).1).high
    (decide (n<17 ∨ 40*upper' < (Q:ℤ))) && tightCheck n len upper'
termination_by len => len

theorem tight_spec (len start : ℕ) (upper : ℤ)
    (hu : partialSum f start*Q ≤ (upper:ℝ)) (hc : tightCheck start len upper = true) :
    ∀ x, start < x → x ≤ start+len → 17 ≤ x → partialSum f x < 1/40 := by
  induction len generalizing start upper with
  | zero => omega
  | succ len ih =>
    rw [tightCheck,Bool.and_eq_true] at hc
    obtain ⟨hlocal,hnext⟩ := hc
    have hstep := (Box.round_fits (row (start+1)).1).2
    rw [show ((row (start+1)).1:ℝ)=f (start+1) from (arithRow_spec _ _ (Nat.lt_succ_self _)).1] at hstep
    have hff : partialSum f (start+1)=partialSum f start+f (start+1) := sum_Icc_succ_top (by omega) _
    have hnew : partialSum f (start+1)*Q ≤ ((upper+(Box.round (row (start+1)).1).high:ℤ):ℝ) := by
      rw [hff,add_mul,Int.cast_add]; linarith
    intro x hs hlen hx
    rcases eq_or_lt_of_le (show start+1 ≤ x by omega) with rfl|hgt
    · have hl := of_decide_eq_true hlocal
      have hl' : 40*(upper+(Box.round (row (start+1)).1).high) < (Q:ℤ) := by omega
      have hreal : 40*((upper+(Box.round (row (start+1)).1).high:ℤ):ℝ) < (Q:ℝ) := by exact_mod_cast hl'
      norm_num [Q] at hnew hreal
      linarith
    · exact ih (start+1) _ hnew hnext x hgt (by omega) hx

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem checked_tight : tightCheck 0 8192 0 = true := by decide +kernel

theorem middle_strict (x : ℕ) (hx : 17 ≤ x) (hu : x ≤ 8192) : partialSum f x < 1/40 :=
  tight_spec 8192 0 0 (by simp [partialSum]) checked_tight x (by omega) hu hx

def smallRat (x : ℕ) := ∑ i ∈ Icc 1 x,(row i).1
theorem smallRat_eq (x : ℕ) : (smallRat x:ℝ)=partialSum f x := by
  simp only [smallRat,partialSum,Rat.cast_sum]
  exact sum_congr rfl (fun i _ => (arithRow_spec (i+1) i (Nat.lt_succ_self i)).1)

theorem small_extrema : ∀ i : Fin 6, smallRat (11+i.val) ≤ 1/40 ∧
    (smallRat (11+i.val) = 1/40 ↔ 11+i.val=15 ∨ 11+i.val=16) := by decide +kernel

theorem small_extrema_real (x : ℕ) (lo : 11 ≤ x) (hi : x < 17) :
    partialSum f x ≤ 1/40 ∧ (partialSum f x=1/40 ↔ x=15 ∨ x=16) := by
  let a : Fin 6 := ⟨x-11,by omega⟩
  have he : 11+a.val=x := by dsimp [a]; omega
  have h := small_extrema a
  rw [he] at h
  rw [← smallRat_eq]
  constructor
  · simpa using (Rat.cast_le (K:=ℝ)).2 h.1
  · have eqv : (smallRat x:ℝ)=(1/40:ℝ) ↔ smallRat x=(1/40:ℚ) := by
      rw [← show ((1/40:ℚ):ℝ)=1/40 by norm_num,Rat.cast_inj]
    exact eqv.trans h.2

end OddMobius

namespace OddMobius
open Packed
theorem certificate : covered := by
  intro i
  exact all_reports i

theorem extrema (x : ℕ) (lo : 11 ≤ x) (hi : x < 536870912) :
    partialSum f x ≤ 1/40 ∧ (partialSum f x = 1/40 ↔ x=15 ∨ x=16) := by
  by_cases hx : x < 17
  · exact small_extrema_real x lo hx
  have h : partialSum f x < 1/40 := by
    rcases le_or_gt x 8192 with h|h
    · exact middle_strict x (by omega) h
    · exact (large_strict certificate x h hi).trans_lt (by norm_num)
  exact ⟨h.le,⟨fun e => False.elim (h.ne e),by omega⟩⟩
end OddMobius

theorem OddMobius.ordinary_host : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R3_H3_R1.H1 := by
  intro x hx hu
  rw [OddMobius.original_sum]
  exact (OddMobius.extrema x hx (by omega)).1.trans (by norm_num)

namespace OddMobius.Weighted
open Finset Real

noncomputable def negLogSum (n : ℕ) : ℝ :=
  -(∑ k ∈ Icc 1 n, f k * log (k:ℝ))

noncomputable def moment (n : ℕ) : ℝ := negLogSum n + partialSum f n * log (n:ℝ)

theorem moment_succ (n : ℕ) :
    moment (n+1) = moment n + partialSum f n*(log ((n:ℝ)+1) - log n) := by
  have ha : partialSum f (n+1) = partialSum f n + f (n+1) := sum_Icc_succ_top (by omega) _
  unfold moment negLogSum
  rw [sum_Icc_succ_top (by omega),ha]
  push_cast
  ring

def logLower (n : ℕ) : ℚ :=
  if n=1 then 6931471803/10000000000 else 2/(2*(n:ℚ)+1)

theorem increments (n : ℕ) (hn : 0<n) :
    (logLower n:ℝ) ≤ log ((n:ℝ)+1)-log n ∧ log ((n:ℝ)+1)-log n ≤ 1/(n:ℝ) := by
  let a : ℝ := n
  have ha : 0<a := by dsimp [a]; exact_mod_cast hn
  have hap : 0<a+1 := by positivity
  have hrat : 1 ≤ (a+1)/a := by rw [le_div_iff₀ ha]; linarith
  have hm := (log_midpoint hrat).1
  have hh := log_le_sub_one_of_pos (div_pos hap ha)
  rw [log_div hap.ne' ha.ne'] at hm hh
  have he : 2*((a+1)/a-1)/((a+1)/a+1) = 2/(2*a+1) := by field_simp; ring
  have he' : (a+1)/a-1=1/a := by field_simp; ring
  rw [he] at hm
  rw [he'] at hh
  refine ⟨?_,hh⟩
  by_cases hc : n=1
  · subst n
    norm_num [logLower] at *
    linarith only [log_two_gt_d9]
  · simpa [logLower,hc,a] using hm

def credit (n : ℕ) (u : ℤ) : ℤ :=
  ⌊(u : ℚ) * (if 0 ≤ u then logLower n else 1/(n:ℚ))⌋

theorem credit_bound (n : ℕ) (hn : 0<n) (u : ℤ) (hu : (u:ℝ) ≤ partialSum f n * Q) :
    (credit n u:ℝ) ≤ partialSum f n * (log ((n:ℝ)+1)-log n) * Q := by
  have hs := increments n hn
  have hlog : 0 ≤ log ((n:ℝ)+1)-log n := by
    have h := log_le_log (by exact_mod_cast hn : (0:ℝ)<n) (show (n:ℝ) ≤ n+1 by linarith)
    linarith
  have hu' := mul_le_mul_of_nonneg_right hu hlog
  rw [mul_right_comm (partialSum f n)] at hu'
  apply le_trans _ hu'
  unfold credit
  by_cases h : 0 ≤ u
  · rw [if_pos h]
    exact (show (⌊(u:ℚ)*logLower n⌋:ℝ) ≤ (u:ℝ)*(logLower n:ℝ) by
      exact_mod_cast Int.floor_le ((u:ℚ)*logLower n)).trans
      (mul_le_mul_of_nonneg_left hs.1 (by exact_mod_cast h))
  · rw [if_neg h]
    exact (show (⌊(u:ℚ)*(1/(n:ℚ))⌋:ℝ) ≤ (u:ℝ)*(1/(n:ℝ)) by
      simpa only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using
        (Rat.cast_le (K:=ℝ)).mpr (Int.floor_le ((u:ℚ)*(1/(n:ℚ))))).trans
      (mul_le_mul_of_nonpos_left hs.2 (by exact_mod_cast (le_of_not_ge h)))

end OddMobius.Weighted

namespace OddMobius.Weighted
open Finset Real
noncomputable section

def gap (t : ℕ) := log ((t:ℝ)+1) - log t
def area (F : ℕ → ℝ) (x : ℕ) := ∑ t ∈ range x, F t * gap t

theorem area_succ (F : ℕ → ℝ) (x : ℕ) : area F (x+1) = area F x + F x*gap x :=
  sum_range_succ _ _

theorem moment_area (x : ℕ) : moment x = area (partialSum f) x := by
  induction x with
  | zero => simp [moment,negLogSum,area,partialSum]
  | succ x ih => rw [moment_succ,ih,area_succ,gap]

theorem dilated_area (F : ℕ → ℝ) (h0 : F 0=0) (k : ℕ) (hk : 0<k) (x : ℕ) :
    area (fun t => F (t/k)) x =
    area F (x/k) + F (x/k)*(log x-log k-log (x/k:ℕ)) := by
  induction x with
  | zero => simp [area,h0]
  | succ x ih =>
    rw [area_succ,ih]
    by_cases d : k ∣ x+1
    · have eq := Nat.div_mul_cancel d
      rw [Nat.succ_div_of_dvd d] at eq ⊢
      have ex : ((x+1:ℕ):ℝ) = ((x/k+1:ℕ):ℝ)*(k:ℝ) := by exact_mod_cast eq.symm
      have e := log_mul (show (((x/k+1:ℕ):ℝ)) ≠ 0 by positivity) (by exact_mod_cast hk.ne' : (k:ℝ) ≠ 0)
      rw [← ex] at e
      rw [area_succ]
      unfold gap
      push_cast at e ⊢
      rw [e]
      ring
    · rw [Nat.succ_div_of_not_dvd d]
      unfold gap
      push_cast
      ring

theorem area_transform (w R : ℕ → ℝ) (h0 : R 0=0) (x : ℕ) :
    area (transform w R) x =
    ∑ k ∈ Icc 1 x, w k * (area R (x/k) + R (x/k)*(log x-log k-log (x/k:ℕ))) := by
  have pad (t : ℕ) (ht : t < x) :
      transform w R t = ∑ k ∈ Icc 1 x, w k*R (t/k) := by
    apply sum_subset (fun k hk => mem_Icc.mpr ⟨(mem_Icc.mp hk).1,(mem_Icc.mp hk).2.trans ht.le⟩)
    intro k hk hout
    have hkt : t < k := by
      by_contra! hh
      exact hout (mem_Icc.mpr ⟨(mem_Icc.mp hk).1,hh⟩)
    rw [Nat.div_eq_of_lt hkt,h0,mul_zero]
  unfold area
  calc
    _ = ∑ t ∈ range x, ∑ k ∈ Icc 1 x, w k*(R (t/k)*gap t) := by
      apply sum_congr rfl
      intro t ht
      rw [pad t (mem_range.mp ht),sum_mul]
      apply sum_congr rfl
      intro k _
      ring
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k hk
      rw [← mul_sum]
      exact congrArg (fun z => w k*z) (dilated_area R h0 k (mem_Icc.mp hk).1 x)

end
end OddMobius.Weighted

namespace OddMobius.Weighted
open Finset Real
noncomputable section

theorem sum_of_areas (w R : ℕ → ℝ) (x : ℕ) :
    (∑ k ∈ Icc 1 x, w k * area R (x/k)) =
    ∑ t ∈ range x, R t * gap t * ∑ k ∈ Icc 1 (x/(t+1)), w k := by
  have filt (k : ℕ) : (range x).filter (· < x/k) = range (x/k) := by
    ext t
    simp only [mem_filter,mem_range]
    exact ⟨And.right,fun ht => ⟨ht.trans_le (Nat.div_le_self _ _),ht⟩⟩
  calc
    _ = ∑ k ∈ Icc 1 x, ∑ t ∈ range x, if t < x/k then w k*(R t*gap t) else 0 := by
      apply sum_congr rfl
      intro k _
      rw [← sum_filter,filt,area,mul_sum]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro t _
      let a := R t*gap t
      have iff' (k : ℕ) (hk : k ∈ Icc 1 x) : t < x/k ↔ k≤x/(t+1) := by
        change t+1 ≤ x/k ↔ _
        rw [Nat.le_div_iff_mul_le (mem_Icc.mp hk).1,Nat.le_div_iff_mul_le (Nat.zero_lt_succ t),Nat.mul_comm]
      have sets : (Icc 1 x).filter (· ≤ x/(t+1)) = Icc 1 (x/(t+1)) := by
        ext k
        simp only [mem_filter,mem_Icc]
        exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans (Nat.div_le_self _ _)⟩,h.2⟩⟩
      rw [mul_sum,← sets,sum_filter]
      apply sum_congr rfl
      intro k hk
      by_cases hc : t < x/k
      · simp only [if_pos hc,if_pos ((iff' k hk).mp hc),mul_comm (w k)]
      · simp only [if_neg hc,if_neg (mt (iff' k hk).mpr hc)]

def boundary (R : ℕ → ℝ) (w : ℕ → ℝ) (x : ℕ) :=
  ∑ k ∈ Icc 1 x,w k * (R (x/k)*(log x-log k-log (x/k:ℕ)))

theorem smooth_identity (w R : ℕ → ℝ) (h0 : R 0=0) (x : ℕ) :
    area (transform w R) x =
    (∑ t ∈ range x, R t*gap t * ∑ k ∈ Icc 1 (x/(t+1)), w k) + boundary R w x := by
  rw [area_transform w R h0]
  simp_rw [mul_add]
  rw [sum_add_distrib,sum_of_areas,boundary]

theorem truncate_area (Y x : ℕ) (hx : Y<x) :
    area (partialSum (truncated Y)) x = moment (Y+1) := by
  rw [moment_area]
  unfold area
  calc
    _ = ∑ t ∈ range (Y+1), partialSum (truncated Y) t*gap t := by
      symm
      apply sum_subset (range_mono hx)
      intro t ht hn
      have := mem_range.not.mp hn
      rw [truncate_large Y t (by omega),zero_mul]
    _ = _ := by
      apply sum_congr rfl
      intro t ht
      rw [truncate_small Y t (by have := mem_range.mp ht;omega)]

theorem signed_moment {Y x : ℕ} (hx : Y<x) :
    moment x = moment (Y+1) +
      (∑ t ∈ range x, residual Y t*gap t * ∑ k ∈ Icc 1 (x/(t+1)), inverseWeight k) +
      boundary (residual Y) inverseWeight x := by
  have hR : residual Y 0=0 := residual_vanish Y 0 (by omega)
  have ident (t : ℕ) : partialSum f t = partialSum (truncated Y) t + transform inverseWeight (residual Y) t := by
    rcases Nat.eq_zero_or_pos t with rfl|ht
    · simp [partialSum,transform]
    · have identity := residual_formula (partialSum (truncated Y)) ht
      have eq (z : ℕ) : partialSum h z - transform oddInv (partialSum (truncated Y)) z = residual Y z := by
        rw [residual,model_transform]
      simp_rw [eq] at identity
      linarith
  calc
    _ = area (partialSum (truncated Y)) x + area (transform inverseWeight (residual Y)) x := by
      rw [moment_area]
      unfold area
      simp_rw [ident,add_mul]
      rw [sum_add_distrib]
    _ = _ := by rw [truncate_area Y x hx,smooth_identity _ _ hR]; ring

end
end OddMobius.Weighted

namespace OddMobius.Weighted
open Finset Real
noncomputable section

theorem inverse_le (k : ℕ) : |inverseWeight k| ≤ (k:ℝ)⁻¹ := by
  have hm : |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=k)
  unfold inverseWeight
  rw [abs_mul]
  by_cases ho : Odd k
  · simp only [oddInv,if_pos ho,abs_inv,abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    simpa using mul_le_mul_of_nonneg_right hm (inv_nonneg.mpr (Nat.cast_nonneg k))
  · simp [oddInv,ho]

theorem log_floor (x k : ℕ) (hk : 0<k) (hqx : k≤x) :
    0 ≤ log x - log k - log (x/k:ℕ) ∧ log x - log k - log (x/k:ℕ) ≤ 1/(x/k:ℕ) := by
  let q := x/k
  have hq : 0<q := Nat.div_pos hqx hk
  have h1 : q*k≤x := Nat.div_mul_le_self _ _
  have h2 : x<(q+1)*k := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self q)
  have hr1 : (q:ℝ)*k≤x := by exact_mod_cast h1
  have hr2 : (x:ℝ)≤((q:ℝ)+1)*k := by exact_mod_cast h2.le
  have hkr : (0:ℝ)<k := by exact_mod_cast hk
  have hqr : (0:ℝ)<q := by exact_mod_cast hq
  have hxr : (0:ℝ)<x := by exact_mod_cast hk.trans_le hqx
  have t1 := log_le_log (mul_pos hqr hkr) hr1
  have t2 := log_le_log hxr hr2
  rw [log_mul hqr.ne' hkr.ne'] at t1
  rw [log_mul (by positivity : (q:ℝ)+1≠0) hkr.ne'] at t2
  have t3 := (increments q hq).2
  change 0 ≤ log (x:ℝ)-log k-log (q:ℝ) ∧ log (x:ℝ)-log k-log (q:ℝ) ≤ 1/(q:ℝ)
  constructor <;> linarith

theorem boundary_bound (Y x : ℕ) (hY : 0<Y) (B : ℝ) (hB : 0≤B)
    (h : ∀ z, Y≤z → z≤x → |residual Y z| ≤ B) :
    |boundary (residual Y) inverseWeight x| ≤ (B/Y)*(1+log (x:ℝ)) := by
  have hYr : (0:ℝ)<Y := by exact_mod_cast hY
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ k ∈ Icc 1 x,(B/Y)*(k:ℝ)⁻¹ := by
      apply sum_le_sum
      intro k hk
      obtain ⟨hk0,hkx⟩ := mem_Icc.mp hk
      have hlog := log_floor x k hk0 hkx
      rcases le_or_gt (x/k) Y with hl|hg
      · simp [residual_vanish _ _ hl,show 0≤B/(Y:ℝ) by positivity]
        positivity
      · have hq : 0<(x/k:ℕ) := hY.trans hg
        have hqr : (0:ℝ)<(x/k:ℕ) := by exact_mod_cast hq
        have hr : 1/((x/k:ℕ):ℝ) ≤ 1/(Y:ℝ) :=
          one_div_le_one_div_of_le hYr (by exact_mod_cast hg.le)
        rw [abs_mul,abs_mul,abs_of_nonneg hlog.1]
        have rr := mul_le_mul (h _ hg.le (Nat.div_le_self _ _)) (hlog.2.trans hr) hlog.1 hB
        calc
          _ ≤ (k:ℝ)⁻¹*(B*(1/Y)) :=
            mul_le_mul (inverse_le k) rr (mul_nonneg (abs_nonneg _) hlog.1) (by positivity)
          _ = _ := by ring
    _ = B/Y*(harmonic x:ℝ) := by
      rw [← mul_sum,harmonic_eq_sum_Icc]
      push_cast
      rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log x) (by positivity)

end
end OddMobius.Weighted

namespace OddMobius.Weighted
open Finset Real
noncomputable section

theorem gap_nonneg {n : ℕ} (hn : 0<n) : 0 ≤ gap n :=
  sub_nonneg.mpr (log_le_log (by exact_mod_cast hn) (by linarith))

theorem gap_block (a b : ℕ) (h : a≤b) : ∑ n ∈ Ico a b, gap n = log b-log a := by
  induction b,h using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [sum_Ico_succ_top hab,ih,gap]
    push_cast
    ring

theorem area_grid (f : ℕ → ℝ) (Y j : ℕ) :
  (∑ t ∈ range (Y*2^j), f t) = (∑ t ∈ range Y, f t) +
    ∑ i ∈ range j, ∑ t ∈ Ico (Y*2^i) (Y*2^(i+1)), f t := by
  induction j with
  | zero => simp
  | succ j ih =>
    have le : Y*2^j ≤ Y*2^(j+1) := by rw [pow_succ,← Nat.mul_assoc];omega
    have h := sum_range_add_sum_Ico f le
    rw [← h,ih,sum_range_succ,add_assoc]

theorem clip_area (f : ℕ → ℝ) {x u : ℕ} (h : x≤u) :
  (∑ t ∈ range x,f t) = ∑ t ∈ range u,if t<x then f t else 0 := by
  rw [← sum_filter]
  congr 1
  ext t
  simp only [mem_range,mem_filter]
  omega

theorem grid_moment {Y x j : ℕ} (hp : 0<Y) (hx : Y<x) (upper : x≤Y*2^(j+1))
    (b c : ℕ → ℝ) (bb : ∀ i, 0≤b i) (cc : ∀ i, 0≤c i)
    (rr : ∀ i≤j, ∀ t ∈ Ico (Y*2^i) (Y*2^(i+1)), t<x → |residual Y t|≤b i)
    (ww : ∀ i≤j, ∀ t ∈ Ico (Y*2^i) (Y*2^(i+1)), t<x →
      |∑ k ∈ Icc 1 (x/(t+1)), inverseWeight k|≤c (j-i))
    (e : ℝ) (hh : |boundary (residual Y) inverseWeight x|≤e) :
    moment (Y+1)-e-(∑ i ∈ range (j+1),b i*c (j-i))*log 2 ≤ moment x := by
  let v := fun t => residual Y t * gap t * ∑ k ∈ Icc 1 (x/(t+1)), inverseWeight k
  let f := fun t => if t<x then v t else 0
  have he : (∑ t ∈ range x,v t) = ∑ t ∈ range (Y*2^(j+1)),f t := clip_area v upper
  have h0 : ∑ t ∈ range Y,f t = 0 := by
    apply sum_eq_zero
    intro t ht
    simp [f,v,residual_vanish Y t (mem_range.mp ht).le]
  rw [area_grid f Y (j+1),h0,zero_add] at he
  have hb (i : ℕ) (hi : i≤j) :
      -(b i*c (j-i))*log 2 ≤ ∑ t ∈ Ico (Y*2^i) (Y*2^(i+1)),f t := by
    let a := Y*2^i
    have ha : 0<a := Nat.mul_pos hp (pow_pos (by decide) _)
    have eq : Y*2^(i+1)=a*2 := by simp [a,pow_succ,Nat.mul_assoc]
    have hs := gap_block a (a*2) (by omega)
    rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by exact_mod_cast ha.ne') (by norm_num)] at hs
    have hg : (∑ t ∈ Ico a (a*2),gap t) = log 2 := by linarith only [hs]
    rw [eq,← hg,mul_sum]
    apply sum_le_sum
    intro t ht
    have ht' : t ∈ Ico (Y*2^i) (Y*2^(i+1)) := by simpa only [eq] using ht
    have g := gap_nonneg (ha.trans_le (mem_Ico.mp ht).1)
    by_cases tx : t<x
    · simp only [f,if_pos tx,v]
      have h := mul_le_mul (rr i hi t ht' tx) (ww i hi t ht' tx)
        (abs_nonneg _) (bb i)
      rw [← abs_mul] at h
      have z := mul_le_mul_of_nonneg_right (abs_le.mp h).1 g
      linarith only [show residual Y t*gap t*(∑ k ∈ Icc 1 (x/(t+1)), inverseWeight k) =
          (residual Y t*(∑ k ∈ Icc 1 (x/(t+1)), inverseWeight k))*gap t by ring,z]
    · simp only [f,if_neg tx]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (bb i) (cc _))) g
  have hs := sum_le_sum (s:=range (j+1)) (fun i hi => hb i (by have := mem_range.mp hi;omega))
  simp only [neg_mul,sum_neg_distrib,← sum_mul,← he] at hs
  have hbound := (abs_le.mp hh).1
  have hm := signed_moment hx
  change moment x = moment (Y+1)+(∑ t ∈ range x,v t)+_ at hm
  linarith only [hs,hbound,hm]

end
end OddMobius.Weighted

namespace OddMobius.Weighted
open Packed Table Finset Real
noncomputable section

def tightMass : Prop := ∀ x, 8192 ≤ x → 660045/1000000 ≤ partialSum h x ∧ partialSum h x ≤ 660245/1000000

def nearLow (j : ℕ) : ℚ :=
  let a := (entry j).1
  let s := statAt expected j
  660045/1000000 - ((a.high:ℚ)+(s.high:ℚ)/((mbase j:ℚ)+1)+105856)/1099511627776

def nearHigh (j : ℕ) : ℚ :=
  let a := (entry j).1
  let s := statAt expected j
  660245/1000000 - ((a.low:ℚ)+(s.low:ℚ)/((mbase j:ℚ)+1))/1099511627776

theorem signed_near (hm : tightMass) (hc : covered) {j t : ℕ} (hj : j<504) (ht : t≤1024) :
    (nearLow j:ℝ) ≤ residual 8192 (mbase j+t) ∧ residual 8192 (mbase j+t) ≤ (nearHigh j:ℝ) := by
  let m := mbase j
  let s := statAt expected j
  let f := fun i => (csum certified (m+1+i):ℝ)
  obtain ⟨_,hp⟩ := reported_genuine expected hc j hj
  change ∀ u ≤ 1024, (s.low:ℝ) ≤ cumul f u ∧ cumul f u ≤ s.high at hp
  obtain ⟨l,u⟩ := abel_inside f m t 1024 _ _ ht hp
  have inc := sum_block certified cert_valid m t
  change _ = weighted f m t at inc
  obtain ⟨al,au⟩ := anchors hc j hj
  obtain ⟨ml,mu⟩ := hm (m+t) (by dsimp [m,mbase];omega)
  obtain ⟨rl,ru⟩ := rounding8192 (n:=m+t) (by dsimp [m,mbase];omega)
  change _ ≤ roundedModel certified m at al
  change roundedModel certified m ≤ _ at au
  change 0 ≤ model 8192 (m+t)*1099511627776 - roundedModel certified (m+t) at rl
  change model 8192 (m+t)*1099511627776 - roundedModel certified (m+t) ≤ 105856 at ru
  simp only [nearLow,nearHigh,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat,Rat.cast_intCast,
    Rat.cast_add,Rat.cast_natCast,Rat.cast_one,residual]
  change 660045/1000000-(((entry j).1.high:ℝ)+(s.high:ℝ)/((m:ℝ)+1)+105856)/1099511627776 ≤ partialSum h (m+t)-model 8192 (m+t) ∧
    partialSum h (m+t)-model 8192 (m+t) ≤ 660245/1000000-(((entry j).1.low:ℝ)+(s.low:ℝ)/((m:ℝ)+1))/1099511627776
  constructor <;> linarith only [l,u,inc,al,au,ml,mu,rl,ru]

theorem signed_far (hm : tightMass) (x : ℕ) (hx : 524288≤x) :
    -(105/1000000:ℝ)-2221/x ≤ residual 8192 x ∧ residual 8192 x ≤ 106/1000000+2221/x := by
  have diff : |model 8192 x-model 8192 536870912| ≤
      (54/100:ℝ)*coeffWeight 8192/x+(54/100:ℝ)*coeffWeight 8192/536870912 := by
    rcases le_total x 536870912 with h|h
    · exact large_model 8192 x 536870912 (by omega) h
    · rw [abs_sub_comm,add_comm]
      exact large_model 8192 536870912 x (by decide) h
  have hh : (54/100:ℝ)*coeffWeight 8192 ≤ 2221 := by linarith only [weight8192]
  have cc := (div_le_div_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) x))
  have dd := (div_le_div_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 536870912))
  obtain ⟨a,b⟩ := abs_le.mp (diff.trans (add_le_add cc dd))
  obtain ⟨hl,hu⟩ := hm x (by omega)
  have hc := dots_fits 8192 536870912
  rw [certified_eq,dot536870912] at hc
  obtain ⟨l,u⟩ := hc
  change (798064968114331015086149:ℝ) ≤ model 8192 536870912 * 1099511627776^2 at l
  change model 8192 536870912 * 1099511627776^2 ≤ (798065799992673581690990:ℝ) at u
  unfold residual
  constructor <;> linarith only [a,b,hl,hu,l,u]

end
end OddMobius.Weighted

namespace OddMobius.Weighted.Grid
open Finset Packed

def units : ℕ := 10000000
def start (i : ℕ) : ℕ := if i < 504 then 8192+1024*i else
  (8+(i-504)%8)*(65536*2^((i-504)/8))

def pages : ℕ → ℕ
  | 0 => 0x64f9d0d376642d4edf734513c827c215871676779804a7d9d540ba6c1695181675d9446469838e90b7d7b535dc7b8b929228091d2325877717d4b75514dcdc6a0d8c01b83bfd82ca
  | 1 => 0x691697529659c172b66ab616c97619215c8966e257669677856e44604716748676f971eb76f9572e46f25567c06f30564f167a6948106f47d58bc6f7f54fc16d6096afc6f1692ce2
  | 2 => 0x67411699d6af957bb668b4d78af67ee178a8690896c13650c15e88652656bb965f896ddc678e579d76a91d77426a6517f796879578b4656c969af6449958606680d58c76c3b58442
  | 3 => 0x61799729f641797666669a57e1067279861d652fd78d164d096e48612fd6aad650d57554698757d16688a1794d6a7d5827d68d3979736888573c2648455bf464fd166646639167ab
  | 4 => 0x6657179ad668e17cb2658fd7d0466b017d2665aad7c9c646857b266373d774b60f8d708f62af9756164575780c65c89802264c8d7a16669e97cf366189801c64fed817564f0972a6
  | 5 => 0x6617d8018658057cff657d17ef7643d1725e65b2171d7676d9816c64a817ad165ed17a4c65895771b6351d75bd6420d78cc649217ced64ac970ed64c1d6b7464fbd7c2f64dc179ad
  | 6 => 0x633a16d6c64c3d74d1661ed81ba66db180a665cd97f7f6610d7fcf656a17cf1663d17cf064d25787263c09710d6379d763263bf5790d63ee56ef16435d72ef6598d7c4d669597bcc
  | 7 => 0x62915789f62e1d7b0a64df57bf665c59868b661ad8785658818446651c9857263d2981cf648b5771d62ca574ab646c17731657397a7463e1d77d064bb97c3c648497a9f64335729b
  | 8 => 0x6161975a8617d576bd610d1764962111773163dbd7e4964bc583956667989036638588736636d89d164e6584f9642f58015634457a77623217496618e173b86201177dd629d97c40
  | 9 => 0x625d97a90630557ac662b797cd162ac97ac66361979d56492d82db63cad8192636457e31632cd7dfc642c180fa6446582b96647183fd676c1866b64a397e2a636c97ccc626cd74d4
  | 10 => 0x629a1768061c15774264009760864331807b6429581a8642e9807b64cc180716336d781762b6d77b8653817f05654ed803d64e697f92652e1842c6415d7fe963ecd7f31638357cb8
  | 11 => 0x6416d7e3562f817bcc62451768562ce97c7a62ca57b4e62ee57b83636ed7d5e6460d7ee96429d8061644b57f5c645717ff76491d827264f39843f651e58507642917c7162f597b85
  | 12 => 0x625f9798f63b51799d643c97e446488980e86448980ba638417d3c62f597baa63f357e8063f75797562789791c633c97da8643f58080645ad821664cb9839164db5827d6525184b3
  | 13 => 0x638017d6064395816a63d317dd963e65805263df97fe7636097be3630b97baf633217cfb63b397f2163b357d6f63a997f22634397de464379811d647f981f964dcd7f1a6334d7bbc
  | 14 => 0x635597c0462e897b36646217d4064ab97f5d63ba97db663e297f4b63efd7f7b63f057f1563d2d8019641a5803d63dd57ec7632a17a18638797c2f638717dd7638e97eb0647597f2a
  | 15 => 0x629f97cf762b097dd462b297be462d0580b86332581c76380d80e8635bd80e9634dd81cb64185801763ec97f2c636d57eac641097f51645c980806368d7cc2636997cab643057bde
  | 16 => 0x631497c37624a57d85630f5809b630697ed5631517eef639f5816b63969823d632d97eee63b7d82fe63479800762ff17f7863d0d8342639e5829b631258068637ed81c4636d18035
  | 17 => 0x64721840d63265811263169809462d5d7fbb626397e3c629ed7ea3630dd81146337580b663d218215639b17f6862b9d7ec662a357f33634997f8b63f6981e8643b5856363b218271
  | 18 => 0x625257d1262d857ee2636c981d86314580e6631b1815963c7d82eb64311841064769844b63c6982296336d8081626ed7c80621fd7b38626f97c0162ca97e8863fa9803c646e1857a
  | 19 => 0x62b6d7d97627757e2662a897e5b6264d7e3a635fd7fbe63955819c63b0d81ba637ad8243637a5825b6385981c263db582df63a6982316329d80e8632597f30628697eed625317cec
  | 20 => 0x629917e6a635ed7ff062c517ee0633c18125630857ede632cd7fb36384581ab6335d804263b8580cf63d8183ce63d7981a16362d813c634d98122629797ede631f1800e637698141
  | 21 => 0x617c17abc621e179f4627ed7e22628e17f206273d7d62636f1805f6485d837164631831863aad81e66387d82196384d827b634e580b162f8d7eae630017fae632dd808562edd7e9b
  | 22 => 0x6321d809463095801762b757f94626457db8623a57d8e62d617ec662da97f3562add7f1062c5d7f47640717fe464675851c63fc983ba645f585f3641ad849363f1582ba633017bd0
  | 23 => 0x633fd805e62f3d7f5f6317180806367982af634f9809662d897e07625597e05628d97cf662f8d7fd162f0180816325d802363cc182606427d846863f95833e638b181a26385981d9
  | 24 => 0x634b1817062dd57f98630b180026389d822f633fd7f1462c797ede62ed57d3d62ef57d4b632dd8124633ad8081639b181926339181b763a058101630d17faa6353d80bf63a2981ce
  | 25 => 0x62bf57ed062cd97fb7631bd801663a55804763e51826b63a1980e462f717f5362e157fa4629857d6d630f57fb262f4180506362d8135635a18181637a982026335181646385981f9
  | 26 => 0x636a5806163891814d63991823f638e9810b62d797e38623197c17625c17c64638b17e99637c98293639ad822463d95843963d19826863849801562b097f9562f657ecc630997fe3
  | 27 => 0x630257f8b62cd97eb1632017f2f63d89828763a7d826563155802a6330980ac62fb9802862b8d7da9629dd7d66635d17fcd63bc5833f63b7182736393580af62f397e8c630b57fc6
  | 28 => 0x62f917eda62cb57f1462bc17e616332d7f73639cd81cc63a1180d062cc97f136347d8034636a982606371981a0632fd7ffe62ec17fd5636c58128636198021630697ff863a5980c2
  | 29 => 0x62c917e2562fe57fa6632a580a662f418028633418146637ed826a63811822663379804362de97f3c631957fe0630d17f9f635a17f4d63861829e63c75838863a597f89632697fbf
  | 30 => 0x62fdd7dea628b57d1162cf57f196393980a163099800462ff5804d6326580a0634b17f89634f98039635f5814363809813263781824f638c1826f63535814562f5d800362bd57db0
  | 31 => 0x78c192a447a54d23f77c2691cb07e459143480c750a2d83c98fe2487770ef6e8c0fcdd0b635318027632197ed562f257e7e639bd80f56393982c963bb582b86384981996353d813a
  | 32 => 0x683556c75689a16ae2690e969106996566f16a36d646f6af75616d6be295dc06d08d59276db9556656e831533e6f6bd4f9b707b54b5d71bc54659733d540557514138fa776092fc8
  | 33 => 0x641257d01642b57c9d644897c28646a97ba0649297b0064c2d7a3f64fd9795465471782e65735777d65a5976b465dfd75cb6623d74bb66741737a66d4571f96749d702367dd16dd6
  | 34 => 0x630998124630fd810b6317180ee631f980cc6329980a4633598074634458039635697ff06361d7fc3636e57f91637cd7f57638dd7f1363a1d7ec363ba17e6263d757ded63fc17d5a
  | 35 => 0x62c75822d62c8d822762ca9822062ccd821762cf5820d62d25820162d6181f262da981e062dd581d562e0981c862e4181ba62e8581a962ed5819562f35817d62fad815f6303d813b
  | 36 => 0x62b6d826f62b71826e62b79826c62b81826a62b8d826762b99826462ba5826162bb9825c62bc5825962bd1825662bdd825362bf1824e62c05824962c1d824362c39823c62c5d8233
  | _ => 0

def bounds (i : ℕ) : ℤ × ℤ :=
  let v := pages (i/16) >>> (36*(i%16))
  ((Int.ofNat (v % 262144))-100000,(Int.ofNat ((v >>> 18) % 262144))-100000)

def localChecks (i : ℕ) : Prop :=
  0 < start i ∧ start i < start (i+1) ∧
  if i < 504 then start i = mbase i ∧ start (i+1)=mbase i+1024 ∧
    ((bounds i).1:ℚ) ≤ nearLow i*units ∧ nearHigh i*units ≤ ((bounds i).2:ℚ)
  else 524288 ≤ start i ∧
    ((bounds i).1:ℚ) ≤ (-(105/1000000:ℚ)-2221/(start i:ℚ))*units ∧
    ((106/1000000:ℚ)+2221/(start i:ℚ))*units ≤ ((bounds i).2:ℚ)

instance (i : ℕ) : Decidable (localChecks i) := by unfold localChecks; by_cases h : i < 504 <;> simp only [h,if_true,if_false] <;> infer_instance
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedPageGroup0 :
    (∀ k : Fin 16, localChecks (0+k.val)) ∧
    (∀ k : Fin 16, localChecks (16+k.val)) ∧
    (∀ k : Fin 16, localChecks (32+k.val)) ∧
    (∀ k : Fin 16, localChecks (48+k.val)) ∧
    (∀ k : Fin 16, localChecks (64+k.val)) ∧
    (∀ k : Fin 16, localChecks (80+k.val)) ∧
    (∀ k : Fin 16, localChecks (96+k.val)) ∧
    (∀ k : Fin 16, localChecks (112+k.val)) ∧
    (∀ k : Fin 16, localChecks (128+k.val)) ∧
    (∀ k : Fin 16, localChecks (144+k.val)) ∧
    (∀ k : Fin 16, localChecks (160+k.val)) ∧
    (∀ k : Fin 16, localChecks (176+k.val)) := by
  exact ⟨(by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedPageGroup1 :
    (∀ k : Fin 16, localChecks (192+k.val)) ∧
    (∀ k : Fin 16, localChecks (208+k.val)) ∧
    (∀ k : Fin 16, localChecks (224+k.val)) ∧
    (∀ k : Fin 16, localChecks (240+k.val)) ∧
    (∀ k : Fin 16, localChecks (256+k.val)) ∧
    (∀ k : Fin 16, localChecks (272+k.val)) ∧
    (∀ k : Fin 16, localChecks (288+k.val)) ∧
    (∀ k : Fin 16, localChecks (304+k.val)) ∧
    (∀ k : Fin 16, localChecks (320+k.val)) ∧
    (∀ k : Fin 16, localChecks (336+k.val)) ∧
    (∀ k : Fin 16, localChecks (352+k.val)) ∧
    (∀ k : Fin 16, localChecks (368+k.val)) := by
  exact ⟨(by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedPageGroup2 :
    (∀ k : Fin 16, localChecks (384+k.val)) ∧
    (∀ k : Fin 16, localChecks (400+k.val)) ∧
    (∀ k : Fin 16, localChecks (416+k.val)) ∧
    (∀ k : Fin 16, localChecks (432+k.val)) ∧
    (∀ k : Fin 16, localChecks (448+k.val)) ∧
    (∀ k : Fin 16, localChecks (464+k.val)) ∧
    (∀ k : Fin 16, localChecks (480+k.val)) ∧
    (∀ k : Fin 16, localChecks (496+k.val)) ∧
    (∀ k : Fin 16, localChecks (512+k.val)) ∧
    (∀ k : Fin 16, localChecks (528+k.val)) ∧
    (∀ k : Fin 16, localChecks (544+k.val)) ∧
    (∀ k : Fin 16, localChecks (560+k.val)) := by
  exact ⟨(by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem page36 : ∀ k : Fin 16, localChecks (576+k.val) := by decide +kernel

theorem cell_spec (i : ℕ) (hi : i<592) : localChecks i := by
  let q := i/16
  have hq : q<37 := by dsimp [q]; omega
  let k : Fin 16 := ⟨i%16,Nat.mod_lt _ (by decide)⟩
  have eq : 16*q+k.val=i := by dsimp [q,k];omega
  rw [← eq]
  generalize q=idx at *
  interval_cases idx
  · exact checkedPageGroup0.1 k
  · exact checkedPageGroup0.2.1 k
  · exact checkedPageGroup0.2.2.1 k
  · exact checkedPageGroup0.2.2.2.1 k
  · exact checkedPageGroup0.2.2.2.2.1 k
  · exact checkedPageGroup0.2.2.2.2.2.1 k
  · exact checkedPageGroup0.2.2.2.2.2.2.1 k
  · exact checkedPageGroup0.2.2.2.2.2.2.2.1 k
  · exact checkedPageGroup0.2.2.2.2.2.2.2.2.1 k
  · exact checkedPageGroup0.2.2.2.2.2.2.2.2.2.1 k
  · exact checkedPageGroup0.2.2.2.2.2.2.2.2.2.2.1 k
  · exact checkedPageGroup0.2.2.2.2.2.2.2.2.2.2.2 k
  · exact checkedPageGroup1.1 k
  · exact checkedPageGroup1.2.1 k
  · exact checkedPageGroup1.2.2.1 k
  · exact checkedPageGroup1.2.2.2.1 k
  · exact checkedPageGroup1.2.2.2.2.1 k
  · exact checkedPageGroup1.2.2.2.2.2.1 k
  · exact checkedPageGroup1.2.2.2.2.2.2.1 k
  · exact checkedPageGroup1.2.2.2.2.2.2.2.1 k
  · exact checkedPageGroup1.2.2.2.2.2.2.2.2.1 k
  · exact checkedPageGroup1.2.2.2.2.2.2.2.2.2.1 k
  · exact checkedPageGroup1.2.2.2.2.2.2.2.2.2.2.1 k
  · exact checkedPageGroup1.2.2.2.2.2.2.2.2.2.2.2 k
  · exact checkedPageGroup2.1 k
  · exact checkedPageGroup2.2.1 k
  · exact checkedPageGroup2.2.2.1 k
  · exact checkedPageGroup2.2.2.2.1 k
  · exact checkedPageGroup2.2.2.2.2.1 k
  · exact checkedPageGroup2.2.2.2.2.2.1 k
  · exact checkedPageGroup2.2.2.2.2.2.2.1 k
  · exact checkedPageGroup2.2.2.2.2.2.2.2.1 k
  · exact checkedPageGroup2.2.2.2.2.2.2.2.2.1 k
  · exact checkedPageGroup2.2.2.2.2.2.2.2.2.2.1 k
  · exact checkedPageGroup2.2.2.2.2.2.2.2.2.2.2.1 k
  · exact checkedPageGroup2.2.2.2.2.2.2.2.2.2.2.2 k
  · exact page36 k

theorem signed_cell (hm : tightMass) (hc : covered) {i z : ℕ} (hi : i<592)
    (hl : start i≤z) (hu : z<start (i+1)) :
    ((bounds i).1:ℝ) ≤ residual 8192 z * units ∧ residual 8192 z*units ≤ (bounds i).2 := by
  obtain ⟨hp,_,hs⟩ := cell_spec i hi
  by_cases small : i<504
  · rw [if_pos small] at hs
    obtain ⟨e,e',h1,h2⟩ := hs
    rw [e] at hl
    rw [e'] at hu
    have ht : mbase i+(z-mbase i)=z := by omega
    have env := signed_near hm hc small (t:=z-mbase i) (by omega)
    rw [ht] at env
    have l : ((bounds i).1:ℝ)≤(nearLow i:ℝ)*units := by simpa using (Rat.cast_le (K:=ℝ)).2 h1
    have u : (nearHigh i:ℝ)*units≤((bounds i).2:ℝ) := by simpa using (Rat.cast_le (K:=ℝ)).2 h2
    exact ⟨l.trans (mul_le_mul_of_nonneg_right env.1 (Nat.cast_nonneg _)),(mul_le_mul_of_nonneg_right env.2 (Nat.cast_nonneg _)).trans u⟩
  · rw [if_neg small] at hs
    obtain ⟨ha,h1,h2⟩ := hs
    have env := signed_far hm z (ha.trans hl)
    have hdiv : (2221:ℝ)/z≤2221/(start i:ℝ) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hp)
      exact_mod_cast hl
    have l : ((bounds i).1:ℝ)≤(-(105/1000000:ℝ)-2221/(start i:ℝ))*units := by simpa using (Rat.cast_le (K:=ℝ)).2 h1
    have u : ((106/1000000:ℝ)+2221/(start i:ℝ))*units≤(bounds i).2 := by simpa using (Rat.cast_le (K:=ℝ)).2 h2
    have lo : -(105/1000000:ℝ)-2221/(start i:ℝ)≤residual 8192 z := by linarith only [env.1,hdiv]
    have hi' : residual 8192 z≤(106/1000000:ℝ)+2221/(start i:ℝ) := by linarith only [env.2,hdiv]
    exact ⟨l.trans (mul_le_mul_of_nonneg_right lo (Nat.cast_nonneg _)),(mul_le_mul_of_nonneg_right hi' (Nat.cast_nonneg _)).trans u⟩

end OddMobius.Weighted.Grid

namespace OddMobius.Weighted.Sieve
def smallValueBank : ℕ → ℕ
  | 0 => 0x2b7f8c058c0bd8adfe3016302f62b7f8c0583b898adfe30160ee262b7f8c057b1db4adfe3015ec76d2b7f8c05723634acdc3515c8d8d2b370d4568fc8cabaf9595a3f232a9f55e568fc8ca9454415a3f232a01c86568fc8ca6c2b215a3f2329b0ac8568fc8ca570e215a3f23295c38855e3524a570e2154cc99295c388547f1b0a400b4151fc6c29002d053c2c8ca400b414c0820289d7a25302080a275e894c08202835c805302080a0d720148b5032835c80522d40c9f1640148b50327522ec522d40c9d48bb144ff3726d7ea0513fcdc9b5fa81410ef826d7ea05043be099467a1410ef825c6c5a5043be0971b1693c913725c6c5a4dfa69c94b0d3137e9a7252c34c4cb928894b0d3132e4a2247de884cb928891f7a2132e4a223bf65a4cb92888bde5e932e4a222f797a4b150e48868bf92c5439221a2fe4940f108868bf91d41d42111ede47507507fddc991d41d41ff772647507507fddc991d41d41e9345e47507507a4d1791111111ce41d844444446c08ee91111111b023ba4000000623051100000015a35a24000000568d689000000111111040000002aaaaa9000000000000040000000000000000000
  | 1 => 0x30471a061b9530c11c68185e243302676e617890cc099db984db11302676e60f46f8c099db983d1be302676e60f46f8c011e4183d1be2fe232660f46f8bf88c9982bd392fe23266069964befc27181a6592f9b9346069964bddf36181a6592f53b706069964bd4edc181a6592f2efac6069964bcbbeb1807dce2f2efac5fd4a38bcbbeb17e248c2f2efac5f3ceecbcbbeb17bc00d2f0827c5ef0034bc209f17a867c2f0827c5ea19f0bc209f17946cc2f0827c5e00fd8bc209f176bdea2edefd65daf7a8bad5a0176bdea2e8b6565daf7a8b983cd976bdea2e360fa5daf7a8b8d83e976bdea2e360fa5d57dd4b8d83e973fd362e360fa5ca5c60b8233517297182ddb0965ca5c60b76c2597124d62ddb0965c49358b6aebc97124d62dabaf25c49358b6aebc97124d62d7aa165c49358b523ed97124d62d16b985c49358b45ae616f8dc82d16b985b7c66cb38a2f96df19b2ce28be5b12b2cb38a2f96c4acb2cac4b85b12b2cb1d54316c4acb2c7550c5b12b2cb1d54316a86d32c7550c5a2f220b1d543166ebbd2c3a61659baef4affa57166ebbd2bfe95c59baef4affa57164fefd2bc00d0593fbf4af003416302f6
  | 2 => 0x32f91b66696b54cbe46d999aed332e37e0666bb4ccb8df819900fe32e37e066403f8cb361e99900fe32cd87a6614164cb361e998505932b73566614164cadcd59979ccd32b735665e7334cadcd59979ccd32a063c65e7334ca25c59979ccd328971665b90c8c9c8f2196e43232723c865b90c8c96b0e196e432324327e65b90c8c8ada5196e432322b69465b90c8c8ada51962402322b6946558ac0c84c6919562b032131a46527c3cc84c691949f0f31fa5a86527c3cc7e96a193d7dd31fa5a864c3dccc7e96a1930f7331fa5a86491238c7e96a191786531fa5a8642abd0c7820c190aaf431e0830642abd0c7195b990aaf431abffa642abd0c6affe98fd6dd319150a63f5b74c6454298efffe319150a6389ed0c6454298d4dfa319150a631cb2cc6454298c72cb319150a62e5290c5d56c98b94a431755b262acdbcc5d56c98ab36f31755b26273c58c56273189cf16313baa66273c58c47a0d189cf16311e8346273c58c403c1989cf163100f066273c58c38bba189cf1630c4b406273c58c29900189cf1630a64006236688c29900187e25430871a261f8950c21c68987e25430871a261b9530c19ce8986e54c
  | 3 => 0x3513a186a31dc8d40e259a8c77235038966a31dc8d40e259a845ac34f34026a116b0d3cd009a7c2dd34e2d5869f0b74d38b561a73f0134e2d5869cfc04d38b561a6ba1334d226669ae84cd348999a6340e34c1542698d038d305509a5acee34b05e4696b3b8d2c1791a524af349f44269492bcd27d109a524af349f44269492bcd27d109a49a22349f4426903bf8d27d109a38342348db9868e0d08d1f06e1a38342346a6a268e0d08d162941a383423458a5068e0d08d11ae09a383423434b7068e0d08d0d2dc1a2f2973434b70689851cd089e19a2614734227866873aacd089e19a13b66340ffa8684ed98d03fea1a13b6633fd518684ed98cff5461a0a56f33ea7c868295bccf5e451a0a56f33c48f868295bccec5dc9a0a56f33b17726802fd4cec5dc9a00bf533b17726802fd4ce78079a00bf5338a74c6802fd4ce29d319f6ecc338a74c67b4384ce29d319e3233338a74c6764afccdd9b519d92bf33766d4673c6e8cdd9b519cf1ba33766d46713c70cd87fe19c4f1c334d7786713c70cce35499c4f1c3338d5266ea4cccce35499b02713338d526696b54cc8f1819a5ad53323c606696b54cc39fb99a5ad5
  | 4 => 0x3665baa6d24e00d996ea9b493803665baa6d0b130d996ea9b3c4c43658bf26cf1310d962fc9b35c94364bae86cd7250d92eba1b35c94364bae86cbcd8cd92eba1b2f363363e72a6cbcd8cd8c4af1b2f3633623d9c6cbcd8cd859f29b2f36336167ca6ca2084d824249b2882135fb8a46ca2084d7ee291b2882135fb8a46ca2084d7b7a39b2882135e03be6ca2084d780ef9b21a5b35d27746c8696cd7129b1b21a5b35c4a6c6c6ade0d7129b1b13c3435b6b226c4f0d0d6dac89b13c3435b6b226c32f2cd6dac89b05aff35b6b226bfa73cd6a1fe9afe9cf35a87fa6bfa73cd6a1fe9af7770359a26e6bdddc0d62f051af7770358bc146bdddc0d62f051af0372357d3466bc0dc8d5ba691af0372356e9a46ba38d8d57f951ae8e36355122a6ba38d8d5448a9ae17b4355122a6b68310d5448a9ada0c4354228c6b68310d508a31ad2885354228c6b2bf50d4cc119acafd435330466b2bf50d4cc119ac35ca35330466aeed2cd4cc119ab405735330466ad015cd4cc119ab405735330466ab0ff0d4cc119aac3fc35235aa6ab0ff0d44e861aac3fc3513a186a916d8d44e861a9c6f33513a186a51ec8d44e861a947b2
  | 5 => 0x37aff706f81fc8debfdc1be07f237aff706f6c838de94cd1bdb20e379a6846f6c838de3e581bdb20e378f9606f56d04de3e581bd04393784ada6f410e4de12b69bcacba3784ada6f2b2e8de12b69bc54c33779a726f1530cddba641bc54c337638346f1530cdd8e0d1bbfbd737638346efef5cdd61591bbfbd737585646ee88c0dd61591bba230374d11a6ee88c0dd34469bba230374d11a6ed1e2cdd34469baeca63741ace6ebb298dd06b39ba913f373637e6ea44fcdcd8df9ba3555373637e6e8d554dcaaa81ba3555372aaa06e7628cdc7c2d9b9d8a3371f0b66e5eda8dc4d6f1b97b6a37135bc6e476a4dc4d6f1b8bfa337135bc6e18560dc4d6f1b86158370780e6e18560dc1e039b8023a370780e6de8b58dc1e039b7432a36fb8266dd0ca8dbee099b6e2ee36fb8266da09a8dbbda31b6826a36ef68c6da09a8db8cf31b6826a36e33cc6d882fcdb8cf31b5bec936e33cc6d57220db5bad1b55c8836ca9026d57220daf8ae1b55c8836b1bd46d57220dac6f51b55c8836b1bd46d3e1e8da94c71b4f87a36989c66d3e1e8da62719b49380368bf326d24e00d9fcff1b4938036728246d24e00d996ea9b49380
  | 6 => 0x389cbf67174794e272fd9c58882389cbf67162208e272fd9c53eca3893832714fb28e229061c53eca3880fa8714fb28e1deb89c53eca3877ae2713d0f0e1b95b9c4f43c386e56e713d0f0e1b95b9c4f43c386e56e712a3f8e1b95b9c45d94386e56e7117650e1b95b9c411d13864d8e7104744e16d551c411d13851cbe7104744e120f39c411d138483ce7104744e0fa899c411d1383ea2670f133ce0fa899c3779e383ea2670dde78e0fa899c3779e383ea2670ca784e0fa899c329e13834dee70ca784e0d37b9c329e13834dee70b6d94e0d37b9c2db653834dee70a3220e0abf51c28c88382115870a3220e084561c28c88381721670a3220e0349c1c28c88380d27070a3220e0349c1c23c51380d270707afa0e0349c1c19b4c38030d27066d30dfe3b39c19b4c37f8ece705285cdfbaff1c14a1737eebfc703e1e8dfbaff1c0f87a37eebfc70299d4df91e21c0a67537da2aa70299d4df68aa9c053d137da2aa70003dcdf68aa9bfade837cfc206feb7a0df3f081bf5a6c37cfc206fd69b0df3f081bf068337cfc206fac98cdf14dc1beb26337c53706fac98cdeea781beb26337ba9e06f9758cdebfdc1be5d63
  | 7 => 0x398b35c7323470e60cbf1cc8d1c397b25c7323470e5ec971cc8d1c397313a7323470e5abf61cc8d1c396afd87313128e58b7c9cc4c4a3962df27302cd8e56ae21cc0b36395ab8872f277ce54a261cbc9df395289872f277ce529489cbc9df394a52272e2008e529489cb460339420e072d180ce508381cb03c03939c1472c0f00e4e7051cac13839316be72b04e0e4c5af9cac13839316be729f91ce4a4259ca7e473929096729f91ce4a4259ca3aed392099a728ebb4e460961ca3aed390face728ebb4e43eb39c9f704390face727dc10e43eb39c9f704390face726cab8e41c761c9b2ae39071d8725b83ce3fa141c96e0f38fe850724a498e3fa141c8e41838f5de87239060e3d77a1c8e41838f5de87227a64e3b4a79c89e9938ed29e7216338e391af1c858ce38dba8e7216338e36ea39c8129038dba8e7204a40e34b5e1c8129038d2d787204a40e34b5e1c8129038d2d7871f2e40e34b5e1c7846838c9eda71e11a0e327b69c73cf138c0f9c71cf3c4e303e71c6f52a38b7fbc71bd4a8e2dfef1c6f52a38aef3a71bd4a8e2bbce9c6acc038a5e1471ab300e297851c6640438a5e147186c78e272fd9c61b1e
  | 8 => 0x3a48f3c74b82e8e923cf1d2a7b13a48f3c749ba38e923cf1d235523a48f3c748d548e923cf1d1fbe33a48f3c7470968e923cf1d188b73a48f3c7453be8e923cf1d115233a41b5a744548ce8e9d09d115233a3a742744548ce8e9d09d115233a3328c744548ce8cca31d0daad3a3328c7428070e8af4d9d0a01c3a2bd367419558e891dd1d065563a24774740a964e874511d02a593a1d144740a964e856a99d02a593a0e3d2740a964e838f49cfeed33a0e3d273eccc8e81b161cfb33239ff4a673eccc8e7df2f1cfb33239f049a73eccc8e7c1269cfb33239e8c0673eccc8e784ce9cfb33239e133a73eccc8e784ce9cf769239e133a73ce758e784ce9cefcfd39e133a73bf3f4e784ce9cebfea39e133a73affa8e766279cebfea39d989e73a09fce747631ce827f39ca24073a09fce709ae1ce827f39c26b87391274e709ae1ce069d39c26b873721fce709ae1cdc87f39baa0273721fce6cb441cdc87f39b2d10736279ce6abe91cd89e739aafa47352c48e6abe91cd0c1e39a317e7343078e68c5f9ccccec39a317e73333b0e66ca71ccccec399337c73333b0e64cdf1ccccec399337c7323470e64cdf1cc8d1c
  | 9 => 0x3af205876320f8ebae6d9d8c83e3aeb9b676320f8ebae6d9d894c33aeb9b676184ccebae6d9d861333aeb9b6760b5e8eb94869d82d7a3ae521a75fe65ceb94869d7c59f3adea0075f167ceb7a801d7917c3adea0075d7510eb7a801d728f73adea0075ca3dceb60441d728f73ad811075bd1a4eb45f29d6f4693ad17ca75afec0eb45f29d68ae13acae0275a2b84eb11039d68ae13abd9ee75a2b84eaf67b9d68ae13ab6f7675a2b84eac1341d68ae13ab04d075955e0eac1341d655783aa99a475955e0ea8b931d655783aa2e4c7587ed4ea70a69d61fb53a9c29a7587ed4ea55a31d61fb53a9568c757a65cea3a891d5e9973a8ea24756cd30ea3a891d57ce93a8ea2475519bcea1f409d5466f3a87d027543f1cea1f409d50fc73a87d0275363c0ea03c91d4d8f03a80f2475287a8ea03c91d46acc3a7a0b8751ab30e9cc879d46acc3a7321e751ab30e9b0c91d46acc3a6c324751ab30e9b0c91d4331e3a6c324750cc78e994da1d4331e3a5e37a750cc78e978de9d3fb0f3a5e37a74f0b9ce978de9d38aa63a572c874e2a98e95cb21d38aa63a572c874d486ce95cb21d319773a572c874b82e8e940471d2e0ba
  | 10 => 0x3b7a71e77a8fe4ede9c79de75543b7a71e7791a78ede9c79de17d73b7496e7785f5cedd25b9dde8ee3b7496e777a3b8edd25b9ddb9e33b7496e7762b18edd25b9dd5b983b7496e774b160edd25b9dcfd073b7496e7733690edbaa19dccda43b6ea867727878edbaa19dc9e1e3b6ea867727878eda2c41dc9e1e3b68b10771b944eda2c41dc6e513b62b2e771b944ed8acb9dc3e4e3b62b2e77038e4ed72b81dc0e393b5cae077038e4ed72b81dbddee3b5cae076eb644ed5a801dbad913b56a0076df43ced5a801db4c7b3b56a0076c6f50ed5a801daeb1b3b56a0076ae93ced5a801daba4f3b56a0076a2578ed5a801da585a3b507d27696168ed41f49da27303b507d27689cc0ed41f49d9f5e13b4a50e767d784ed29439d9f5e13b4a50e767d784ed10759d9f5e13b3de78767d784ecf79e1d9c41f3b3de787664924ecf79e1d960603b37a7e7658180ecc5979d960603b2b2167658180ecac859d960603b24d807658180ec7a309d960603b1e8c2764b7b4ec60ed1d92ded3b11e7e764b7b4ec479f9d8fb3e3b0b8f8763ecf8ec14d29d8fb3e3b0534a763ecf8ec14d29d8c83e3afed2276320f8ebe1b49d8c83e
  | 11 => 0x3c2d1ba787c2ecf09f0e9e1f0bb3c2269e787c2ecf089a79e1c5df3c2269e7866bd0f089a79e19af43c1d0907866bd0f074241e19af43c1d0907866bd0f074241e16fc13c17a0c785bf04f05e831e144713c1234e78511c4f048d39e119033c1234e783b61cf0330e1e0ed873c0cc38783b61cf0330e1e0c1de3c074c87830778f01d321e096173c01d1c782585ceff1549e096173bf6d6a782585cefc5591e096173bebd40782585cefaf501e096173be64de782585cef83179e096173bdb3c0782585cef6cf01e069b93bdb3c0781a6e4ef6cf01e03d3c3bd5aa6780f4f0ef56a99e010a03bd5aa67804280ef56a99dfe3e43bd011077f8f90ef40441dfb7093bca73a77edc24ef29ce9df8a0f3bc4d2677e283ceefcbc9df8a0f3bb989e77e283ceee6279df8a0f3bb3e0a77e283ceecf829df8a0f3bae33677e283ceeb8cd9df5c953ba882277d7254eea2089df2efa3ba2ccc77cbbe8ee74559df2efa3b9d15677cbbe8ee5d679df2efa3b919c677cbbe8ee46719df2efa3b8bdaa77cbbe8ee2f6a9df2efa3b8614c77cbbe8ee18531df00bb3b8614c77b49acee18531ded26b3b8614c77a8fe4ee01119dea3f9
  | 12 => 0x3cc706c7967de0f31c1b1e578043cc216c795e010f2f4949e578043cbd25279541acf2e0c21e5506b3cb8308794a2e8f2e0c21e500fc3cb830879403f0f2ccd71e500fc3cb335c7936464f2ccd71e4b12a3cb335c79224b8f2b8d31e4892e3ca932279224b8f2a4c89e4610d3ca9322790e37cf2a4c89e438df3ca4294790e37cf290a51e438df3ca429479041f8f27c6e9e4107e3c9a0c679041f8f268319e4107e3c94f9e79041f8f23f971e4107e3c8fe5c79041f8f22b399e4107e3c85b5679041f8f2026b1e4107e3c809ac78f9e70f1edf39e3e79c3c765d678f9e70f1c4f11e3e79c3c6c19878f9e70f1b0661e3e79c3c6c19878ef9acf1b0661e3952d3c6c19878e54b4f1b0661e36bd53c66ecc78daf54f186f99e36bd53c5c8e478daf54f172391e342473c5c8e478d091cf172391e342473c5757678d091cf15d5d9e318833c521d278c620cf148749e2eea33c521d278b12d8f148749e29abb3c4cdc078a6aecf133701e29abb3c4cdc0789c258f11e569e270963c424d8789c258f0f40f1e270963c37b82789c258f0c9ab1e270963c2d1ba789c258f0b46e9e2460f3c2d1ba789183cf0b46e9e21b6c
  | 13 => 0x3d424a67a5e8e8f4f6d91e97a3a3d3920c7a5e8e8f4e4831e955833d3488a7a5560cf4d2229e930b73d3488a7a42f84f4bfb21e90be13d2fec87a42f84f4bfb21e90be13d2b4c67a42f84f4ad319e8e6d53d26a9a7a39b54f49aa69e8c1b43d26a9a7a27220f49aa69e877513d220187a1dd44f488061e852053d220187a14814f475551e852053d1d5547a0b260f462991e82c983d13f5e7a0b260f44fd79e8070a3d0f42c7a01c28f42a391e8070a3d0a8e479f856cf42a391e7e15b3d0a8e479eee58f417509e7bb963d05d4279e56e8f4045d1e795ba3d0117479dbf20f4045d1e76fc83cfc56279dbf20f3de4e9e76fc83cf793a79dbf20f3de4e9e7499d3cf793a79d2674f3de4e9e7235b3cf793a79bf438f3cb229e6fd0e3cf2c8a79b5aa8f3b7ea9e6d6aa3cedfaa79ac0bcf3b7ea9e6b02f3ce928679ac0bcf391529e6b02f3cdf7f679ac0bcf36aa31e6b02f3cdaa8c79a25b8f36aa31e662a13cdaa8c798ef20f36aa31e614e43cdaa8c7985390f36aa31e614e43cdaa8c797b770f357191e5eddc3cd5c64797b770f357191e5c6b03cd5c647967de0f343771e59f783ccbf3c7967de0f32fcf1e59f78
  | 14 => 0x3d9e81a7b4e10cf67a069ed38433d9e81a7b4582cf668e59ed160b3d9a3967b4582cf668e59ecf3b73d95edc7b3cedcf646841ecf3b73d91a107b3451cf635479ecd1473d8d51e7b3451cf635479ecaebb3d8d51e7b23098f635479ec69883d8d51e7b11b80f623ef1ec46e03d84a487b11b80f601301ec46e03d804c07b0904cf601301ec24133d7bf007b0904cf5de4b1ec24133d7792c7b0904cf5cccc9ec24133d6ed267b0904cf5a9c19ec24133d660d27b0904cf598349ec00f03d660d27b003c0f586991ec00f03d61a647b003c0f586991ebdda63d5d3bc7af7698f574ef1ebba483d5d3bc7ae5b84f574ef1eb96e13d58cc67ae5b84f563319eb96e13d58cc67adcd48f563319eb4fb93d58cc67acb058f563319eb086a3d58cc67ab92d0f551519eae4b43d4fdb27ab92d0f53f6c9eac0e03d4fdb27ab0380f53f6c9eac0e03d4b5cc7ab0380f52d731ea9ce33d4b5cc7a9e370f52d731ea54cb3d4b5cc7a9532cf52d731ea54cb3d46d6c7a9532cf51b5b1ea54cb3d46d6c7a8c21cf51b5b1ea30873d46d6c7a830b8f509299ea0c2e3d424a67a79f04f509299e9c3493d424a67a67b1cf509299e97a3a
  | 15 => 0x3e0145e7c3f000f805179f0dbf43e0145e7c36fd0f805179f0bbd83dfd4167c2ef60f7e4ef9f0bbd83df53567c2ef60f7d4d59f09b9c3df53567c1ed60f7c4af9f07b583ded2167c1ed60f7b4859f07b583ded2167c1ed60f7b4859f05aeb3ded2167c0e9d8f7a4471f03a763de50107c0e9d8f783bd1f03a763ddcdc87c0e9d8f773721f03a763ddcdc87c0e9d8f773721f019c73dd8c587c0671cf752b61f019c73dd09487c0671cf731e99f019c73dcc7a67bfe3b8f721789eff8ee3dc85e27bf6010f721789efd8043dc43ec7bf6010f710fb1efb7013dc43ec7be57d4f710fb1ef74e03dc01b27bdd380f7006c9ef53ba3dc01b27bd4ee8f6efd11ef53ba3dbbf447bd4ee8f6efd11ef32723dbbf447bc4484f6df241ef11213db7c907bbbefcf6df241eece543db7c907bab380f6df241ee8b643db39867ba2d90f6ce619ee8b643daf6587ba2d90f6acc61ee8b643da6fc87ba2d90f69bf21ee69b33da6fc87b91fe4f69bf21ee26363da6fc87b811a8f69bf21ede2953da6fc87b78a54f68afe9ede2953d9e81a7b78a54f67a069edc09c3d9e81a7b67a68f67a069ed9e9a3d9e81a7b5f218f67a069ed5a69
  | 16 => 0x3e6e3627d009e4f9b8d89f3e4513e6e3627cf1888f9b8d89f3c6223e6e3627ce9f90f9b8d89f3899f3e6a6ca7ce267cf99a891f3899f3e66a247cdad14f99a891f34ce33e66a247ccb9e8f98b511f32e7a3e62d447ccb9e8f98b511f30ffc3e62d447cbc5d8f98b511f2d2e93e5f01c7cb4ba4f96cb91f2d2e93e5759e7cb4ba4f94e129f2d2e93e4fae67cb4ba4f93eb99f2d2e93e4bd667cb4ba4f91ff59f2d2e93e47fd67cad068f91ff59f2b41a3e47fd67ca54f0f910829f2953c3e4420a7c9d93cf910829f2575b3e4420a7c95d6cf901011f2575b3e3c5ee7c95d6cf8e1f21f2575b3e387c87c95d6cf8e1f21f238393e387c87c86440f8e1f21f1f9df3e349587c7e77cf8d2561f1f9df3e349587c76a5cf8c2ae9f1da973e2cc0c7c76a5cf8a3539f1da973e24e827c76a5cf883e99f1da973e1d0ba7c76a5cf8646f9f1da973e191be7c76a5cf8646f9f1bb0a3e191be7c6ec28f8646f9f19b6d3e191be7c5ef20f854999f17bc83e112fe7c5ef20f834e19f17bc83e093fe7c5ef20f824ff9f17bc83e093fe7c56fd0f824ff9f15bf43e054367c56fd0f805179f15bf43e0145e7c4f000f805179f11c04
  | 17 => 0x3ed0b847db0f30fb34a39f6c3cc3ecd28e7db0f30fb26601f6c3cc3ec99807db0f30fb18161f6c3cc3ec60587da9cc4fb09c59f6a7313ebedc87da9cc4fafb721f68a833ebedc87d9b73cfaed149f66dcf3ebb4527d94438faed149f6510e3ebb4527d94438fadeaa1f6510e3eb7aa87d8d0ccfad0391f634333eb07147d8d0ccfab34d9f634333eacd367d85cf8faa4cf9f6173e3ea933e7d85cf8faa4cf9f5fa353ea591e7d7e8d4fa96479f5dd1f3ea1ee47d7747cfa87b91f5bffc3e9e4907d6fff0fa79241f5a2cb3e9aa227d68b2cfa6a889f5a2cb3e96f987d68b2cfa4d409f5a2cb3e8fa5e7d68b2cfa2feb1f5a2cb3e8bfac7d615acfa2feb1f568053e8bfac7d52a60fa2feb1f54a983e8bfac7d52a60fa212a9f54a983e884aa7d4b440fa212a9f50f813e884aa7d3c7acfa125c1f4f1eb3e80e287d3c7acfa038a1f4f1eb3e7d2c67d3c7acf9f4b19f4f1eb3e797487d3c7acf9e5d21f4d4253e797487d2d960f9e5d21f4b6583e797487d261f4f9d6e11f4987d3e75b847d1ea50f9d6e11f45ca43e75b847d17290f9c7e21f45ca43e71f887d0fa7cf9c7e21f420933e6e3627d0824cf9b8d89f40279
  | 18 => 0x3f34f967e509b4fcd3e59f927723f34f967e431c8fcd3e59f90c723f3197e7e431c8fcc65f9f90c723f3197e7e3c56cfcb8d11f8f15b3f2e3447e358e0fcb8d11f8bb103f2ace87e2ec40fc9da01f8bb103f276807e27f58fc90009f89fd63f240027e27f58fc90009f89fd63f209607e27f58fc74ac9f89fd63f1d2b27e211e4fc66fb9f884793f19bee7e1a444fc59449f869113f12e2a7e1a444fc4b8a9f869113f0f72a7e1a444fc30079f869113f089067e1a444fc14789f869113f051e27e1a444fc06a99f869113efe35e7e1a444fbf8d79f84d683efe35e7e135a0fbeafd1f84d683efabf47e0c6b4fbeafd1f815ec3efabf47dfe890fbdd161f7fa243ef3cb07dfe890fbcf2c1f7de4a3ef04f07df7928fbc13c1f7de4a3eecd187df7928fba54d1f7de4a3ee5d447df7928fb89521f7de4a3eded407df7928fb6d4b1f7de4a3edb52c7df08e4fb5f3f9f7c2393ed7cfe7df08e4fb5f3f9f7a6163ed7cfe7de27b4fb5f3f9f789ed3ed7cfe7ddb6dcfb5f3f9f7517b3ed7cfe7dcd4e4fb5f3f9f718f13ed7cfe7dbf288fb5f3f9f6fca23ed44487dbf288fb42e11f6fca23ed0b847db80e8fb42e11f6c3cc
  | 19 => 0x3f808267f0918cfdf5391fc24633f7a1987f0918cfddb909fc24633f73ae27f0918cfdc1de1fc24633f707787f0918cfdc1de1fc0aa33f6d3ee7f02a8cfdb4fb9fc0aa33f6a0507f02a8cfda8141fbf0ce3f6a0507efc338fda8141fbd6ef3f66c887ef5bbcfd9b221fbd6ef3f66c887ef5bbcfd9b221fbd6ef3f66c887ef5bbcfd8e231fbd6ef3f6388c7eef3acfd8e231fba2e23f6388c7ee2350fd8e231fb6ec03f6388c7edbb00fd8e231fb54a23f6388c7ece9f8fd810e9fb3a7e3f5cfde7ece9f8fd73f79fb204a3f5cfde7ec8128fd73f79fb060c3f5cfde7ebaf20fd73f79faebc83f5cfde7eb45e4fd73f79fab7253f5cfde7ea7330fd66c81fa9ccc3f59b207ea09a0fd66c81fa67fe3f59b207e9363cfd598d9fa4d8f3f566367e9363cfd4c4d9fa4d8f3f531367e8cc28fd4c4d9fa187f3f4fc167e861fcfd31ba9fa187f3f4c6ea7e7f790fd31ba9f9e3433f4919e7e78d0cfd24679f9e3433f4919e7e72248fd24679f9addb3f45c247e6b76cfd17091f993193f426947e64c64fcfc3e9f993193f3f0fa7e5e118fceed21f978463f3bb487e5e118fce1601f978463f385807e57570fce1601f9426d
  | 20 => 0x3fcb1887fb8dd0ff202e1fee3743fc4fde7fb8dd0ff13f79fecb033fc1ef27fb2c0cfefb7f1fecb033fbedfc7fb2c0cfefb7f1fecb033fbbcea7fb2c0cfeef3a9feb2763fb8bc67fac9d8fed6a61feb2763fb29607fac9d8feca581fe99d63faf8167fa6758feb1b09fe99d63fac6c27fa6758feb1b09fe81233fac6c27f9a1acfeb1b09fe4fae3fa953e7f93eb8fea54f9fe4fae3fa953e7f8db8cfea54f9fe1e133fa63947f8784cfe98e51fe1e133fa31d67f8784cfe80041fe1e133fa00107f814acfe80041fdec3e3fa00107f74d30fe80041fdd34c3fa00107f6e940fe73839fdba503f9ce0e7f6e940fe66fe9fdba503f99bfa7f68504fe5a749fda1413f969d27f620a0fe4de59fd88283f905507f620a0fe41541fd6f003f905507f5574cfe41541fd55d33f905507f4f270fe41541fd3c9c3f8d2ce7f4f270fe28109fd3c9c3f86dac7f4f270fe1b6b1fd234c3f86dac7f427dcfe0ebe1fd09f73f83af87f427dcfe0ebe1fcf0933f808267f3c24cfe02099fcd7253f808267f35c94fe02099fcbdad3f808267f290c0fe02099fc8aae3f808267f1c49cfe02099fc71273f808267f15e58fe02099fc3dff
  | 21 => 0x4027bbc802f901009eef200a6f44027bbc8023e91009eef2008fa44027bbc801e131009eef20060ef4024cfa80183bd00878c20060ef4021e3080183bd007bd520060ef401c07080183bd00701c20060ef401917a80183bd00589f20060ef401627c80125b100589f20031e4401627c800c79100589f20031e4401627c800693d004cd2a001a4f401334a800693d004cd2a0002ad401334a7ffac1d0040fd9ffeb07400d4987ffac1d00294c9ffeb07400a5327ffac1d00294c9ffd34b400a5327feee2d00294c9ffa3c640075a07fe8f190011811ffa3c640016607fe8f18fff9ac9ffa3c63ffe6b27fe2facfff9ac9ff8beb3ffe6b27fdd01cffedb89ff74073ff87087fdd01cffd5c99ff74073ff57267fd7044ffd5c99ff44173ff27287fd105cffbdc89ff44173fef7227fd105cffbdc89ff44173fef7227fcb018ffbdc89ff13f13fec6ee7fc4fc4ffa5ac9ff13f13fe666c7fc4fc4ff8d871ff13f13fe05c47fc4fc4ff81711ff13f13fdd55a7fc4fc4ff75569fefbb73fda4de7fbeedcff69379fee3743fd744e7fb8dd0ff50ed9fee3743fd43b67fb8dd0ff44c31fee3743fd130c7fb8dd0ff38939fee374
  | 22 => 0x4071c1a80c364501c706a02f749406ef8280bdd2501b0b8a02f749406c2e280b83d501b0b8a02ca9d406c2e280ad10501b0b8a029de2406961c80a778901a5872029de2406961c80a1ddd01a58720271084066936809c421018f1220271084060f52809c4210183d4a025a894060f5280910190178912024406405e2448091019016d49a024406405880080910190162002022d6f40588008085b510156b0a0216d44052d7c8085b51014b5f202002d4052d7c80800b5014b5f202002d405001680800b5014005a01e9764050016807a5d9014005a01d2b7404d2908074add012940a01d2b7404a5028074add012940a01d2b7404a5028074add012940a01bbe0404a5028069415011dd1201a5054047744806388501125d2018e214044974805dcd50106e520177354041b9480581050106e52016041403ed9c805810500efe720160414039194805810500e4652014938403637a80524e100d8dea013227403637a8046c4900cd522011b1240335488046c4900c1c12011b1240307048040fb100b62c20103ec402d8b0803b2f900b62c200ecbe402d8b0803561d00aa8ea00d5874027bbc803561d009eef200d587
  | 23 => 0x40b075a8166d2902c1d6a059b4a40adc9e8166d2902b727a0585e940adc9e815c21102ac73a05708440a86f6815c21102a1bda055b1440a5c108156c51029704205459d40a5c108151675028c45205459d40a3114814c06d028c452051a9640a3114814143502817ea05050d40a05fa813bdf50276b4a04ef7d409dad281367990276b4a04d9e6409dad2813111d0276b4a04aea5409dad281263fd0276b4a0498ff409af7881263fd026105a0498ff40958ac81263fd02562b204834740958ac8120d1d02562b2046d874092d26811b61d0240662046d8740901988115ef102406620441ed4090198810b06d02357b2042c1b408aa38810b06d022a8e2042c1b408aa3881058e9022a8e2040055408aa3880fa9b1022a8e203ea6c408aa3880f51f1021f94203d47c4087e5080efa11021f94203a8884087e5080ea221021f9420392854087e5080e4a15021f942037c7a408523480df1e90209842037c7a407f9e480df1e901fe792036660407cda880d998101f36a2036660407cda880d40ed01e855a03503b40774fc80d40ed01d226a03503b407489a80ce81901d226a0323cd407489a80c364501c706a030d91
  | 24 => 0x40e74ec82092e1039d3b208103940e74ec82040e5039d3b207fbb340e4bda81feecd0392f6a07e72740e22ba81f9c9d0388aea07e72740e22ba81f4a45037e61a07d29140df98681f4a45037e61a07d29140df98681f4a45037e61a07bdea40dd03281ef7a90369b5a07bdea40d7d7481ef7a9035503207bdea40d2a9c81ef7a9034aa7207a92f40d2a9c81ea4bd034046207a92f40d011881e51a90340462077fa140d011881dab55034046207560640d011881d04cd0335db207413340cd76c81cb1690335db2072c5a40cd76c81c5de9032b69207177a40cada481c0a4d032b69206eda840cada481b62e90320f0a06d8ba40c83c281b0f150320f0a06c3c540c83c281b0f15031671206c3c540c2fbe81b0f15030befa06aebf40c05ac81abafd03016b20699b240bdb8c81a66c902ec5920699b240bb16481a126d02ec59206849b40bb164819bdf502ec592065a5b40bb16481914d902ec59206300d40bb1648186b8502ec5920605b140bb164817c1f902e1bda05f07e40b86f6817c1f902e1bda05db4040b5c748176d0102cc7aa05db4040b075a8176d0102c1d6a05c5f440b075a81717d102c1d6a05b0a1
  | 25 => 0x41239808295dcd048e6020a577341212108295dcd04848420a5773411ea948295dcd047aa520a43b2411ea94828bfb50470c120a2fed4119b6e828bfb50466dba0a1c1f41173cc828707d045cf320a084b41173cc828212d04530620a084b411245e828212d043f27a0a084b410fc9e827d1a1043f27a09e082410fc9e8273265043531209cc99410d4c4826e2a5043531209b8a9410d4c4826e2a5043531209a4b0410d4c482642d10435312097cb5410d4c4825f2d504353120968b0410acb2825a2c1042b2ca0954a4410acb28255291042b2ca094092410acb2824b1f5042b2ca091865410847c824619504170fa0918654105c3e824110d040cfd20904434100ba4824110d0402e920904434100ba4823c05503f8d0208f01540fbad6823c05503eeb5a08dbdd40fbad68231e8903e496a08c7a240f925a822cd8103e496a089f1b40f925a8227c6d03da712089f1b40f69c48222b3103da712088acc40f69c4821d9dd03d045208767740f185e821d9dd03bbe8208767740eefa0821885503bbe8208621540eefa0821885503b1b2208621540ec6c8821369903b1b2208393440e9dde820e4d1039d3b2083934
  | 26 => 0x4169bfa831370905a6fea0c3ac84167600830eb2105940020c3ac84165000830eb21058a7d20c3ac841629f48309f010580f7a0c27c041603de83052c90580f7a0c01a1415ddb68300685056de220c01a1415b78882fba21056de220bee88415b78882f6da5056de220bdb69415913e82f6da505644fa0bc841415913e82ed459055ab920bb5164156ae482e879905511fa0ba1e6415447e82e879905511fa0b8ead4151e0682e3ab5053de220b8ead414f78882dedad053de220b6826414d0fa82da09905343ea0b54dc414aa6082d5371052a9820b54dc41483ba82d5371051743a0b54dc4145d0e82d060d051743a0b2e274145d0e82c6b21051743a0b1ac84145d0e82c1d8d051743a0af3fb4145d0e82bcfed050d8d20af3fb4140f5482bcfed0503d520ae088413e86882b822104fa1a20acd0f413c17082b343d04e69ca0acd0f413736e82b343d04dcdba0acd0f4134c5e82b343d04d317a0ab9844134c5e82a97d904d317a0a9265413253682a499504bf8220a9265412d6d482a499504b5b520a7ec8412d6d4829fb2104b5b520a6b25412af88829ac9504a20da0a6b2541260de829ac95048e6020a6b25
  | 27 => 0x41af9ee836bf1506b55520dafc541ad55483675d906b55520d9d7641ad55483675d906b55520d9d7641ab0a083675d906ac2820d8b1a41a8be28362c690699c7a0d8b1a41a671e835e2d90699c7a0d664f41a424a835993d06875ca0d664f41a1d72835993d067e2420d664f419f8908354f6d067e2420d53db419d39e8354f6d0674e7a0d415f419d39e834bb81066ba720d2ee04198994834bb8106626520d2ee04196480834bb81064fda20d2ee04191a4a834bb81063d49a0d2ee0418cffe834bb810633ffa0d2ee0418cffe83471190633ffa0d09aa418cffe83426a9062aaea0d09aa418857083426a906215c20cf703418601c833dc0d06180720cf7034183abe833dc0d060eafa0ce4514183abe8334671060eafa0cd19c418154a8334671060552a0cbedf417efca832fb7d05fbf2a0cac1c417ca40832b07105f29020c9954417ca408321a2505e92920c8689417a4a48321a2505e92920c8689417a4a48321a2505dfbca0c86894177ef28321a2505dfbca0c73ab4175930831cead05ccda20c73ab4170d9a831cead05c366a0c73ab416e7c2831cead05b07920c73ab416c1e483182e505a6fea0c60b9
  | 28 => 0x41ee98683e0b9507b18c20f82e541ec63083dc4e107b18c20f5f8841ec63083d7e2107a8b1a0f5f8841ea2c683d7e21079fd4a0f5f8841e7f5283d3731079fd4a0f3c0e41e5bd083cf039078e12a0f3c0e41e384a83ca92107852ea0f2a4841e14ba83c61f507852ea0f187d41e14ba83c1ab5077c45a0f06ad41df11683c1ab507735a20f06ad41da9b483c1ab5076a6d20ef4d141da9b483b8bc9076a6d20ed11141da9b483b4445076a6d20ebf2b41d85e283afcad07588320ebf2b41d3e3083afcad074f8c20ead3b41d3e3083a6d21074f8c20e895341d3e30839dd6d074f8c20e775b41d1a36839dd6d07468da0e655c41d1a368394d69073d8ba0e535a41cf62e839054d073486a0e415341cae02839054d072b80a0e2f4441cae02838bd11072b80a0e2f4441c89d6838bd1107196920e2f4441c416e838bd1107074ca0e2f4441bf8f0838bd1106f52aa0e2f4441bd4aa838747906f52aa0e1d1e41bb054838747906e2fea0e1d1e41b8bfa8382bb906e2fea0df8bb41b8bfa8379a1906d9e2a0de68641b678a837513106d0c420dd44c41b4310837513106d0c420dc20a41b4310836bf1506c7a0a0dafc5
  | 29 => 0x42293008448c1508a4c021111f142270d484447c50893a8a1111f14224ea284403590893a8a10efb94224ea28437a690893a8a10de9a4222c5a8437a69088283a10de9a421e7bc8437a690879ef210cd6f421c56284335bd0868c0a10cd6f421a302842f0f50868c0a10ab09421a302842ac250868c0a1099d0421808c8426741085784a1099d04215e128422241084ee3a1088904213b8e841dd31084640210774c4211900841980d0846402106603421190084152d50846402104365420f65c8410d95083d972103210420d3ae840c8410834eba1020b7420d3ae84082dd0834eba1020b7420d3ae84082dd082c3a21020b74208e1e84082dd081ad3a1020b74206b4e8403d3508121da100f4d42025988403d350809662100f4d420259883ff76908096620ffdda420259883ff76908096620fec5f420259883f6b890800a6a0fdae2420029a83f258107f7e4a0fc96041fbc8483f258107ef2120fb7d741fbc8483edf5d07e65a20fb7d741f764883edf5d07d4c8a0fb7d741f2ff883edf5d07cbfe20fb7d741f0cc483edf5d07c33120fb7d741ee98683edf5d07ba61a0fb7d741ee98683e98cd07ba61a0f948d
  | 30 => 0x425da2e84be4cd096e48212f933425b92084ba2a9096e48212d81f425b92084b1e49096e48212b70342597fc84adc0d0965ff212a66f42597fc84a99bd0965ff21295d742576c884a575d09556421295d7425345484a575d094d152128536425130e84a14d90944c3a127491425130e8498fa90944c3a1263ea424f1b88498fa909341721263ea424d05c8494ce9093417212533a424aef48494ce9092bbd21242844248d848490a11091b03a1242844246c0e8490a110912a42124284424290e8490a11090a43a1231c14240782848c70508f97ca1231c1423e5f284883dd08f97ca12102b423e5f2847fd7508f97ca11ff5d423c44c847fd7508f113211ee88423c44c84776c508e8a6211ddb1423a29884776c508e8a6211ccd3423a298846efcd08e035211bbf342380d4846efcd08d7c1a11bbf34235f06846efcd08d7c1a11ab084235f06846ac2108d7c1a119a184235f06846249908d7c1a1178324233d18845e0c908cf4621178324233d188459cdd08c6c7a116737422f91e8459cdd08b5c6a116737422b5128459cdd08ad44a115631422930084558c508a4c021145264229300845149908a4c02113417
  | 31 => 0x429a8048513c890a61ffa144f2242967f48513c890a51f9a144f2242947e6850fc650a49f42143f1942927d0850bc310a41eca142f0c428e790850bc310a39e42142f0c428e790850bc310a31d8a142f0c428a730850bc310a29cc2141ef1428a7308507bc50a21bca141ef142886f28503b410a21bca13fead42886f284ffab50a19a9213fead42866a484fba110a1193a13ee8442825f484fba110a0165a13ee84427e53484fba1109f94d213de51427e53484f387109f94d213ce1c427e53484ef78d09f94d213ada8427c4ba84eb6a109f12ea139d69427c4ba84e349d09e90ca138d2742783a684e349d09e0e9a138d2742783a684e349d09d8c3a138d27427427284e349d09c874a138d27427012e84e349d09b821a138d27426bfda84e349d09aff6a137ccf4269f2684df33d09a7c9a137ccf4267e6884df33d099769a137ccf4263ce084df33d098f382136c6a4261c1284db1a9098704a136c6a4261c1284d6ffd097ece2135bff425fb3884d6ffd097ece2134b8d425fb3884cec65097ece2132aa3425fb3884c68ad097ece21309b1425fb3884c26c5097ece212f933425fb3884be4cd097ece212f933
  | 32 => 0x10a6a012144f22
  | _ => 0
def smallValue (i : ℕ) := (smallValueBank (i/64) >>> (54*(i%64))) % 18014398509481984
def rankWordBank : ℕ → ℕ
  | 0 => 0x66a065c833d2200278e59047040dcff181182cb0655063c243841b810042bd1d3c3ac46ed739406063a06246a8240fd604f14990075ba008eb06a26061f060a454101d0c4ac3e3f9a2e762b3912c100060405f116116a042a8db4dd89ce85e3d150022205e305dc779b4ba3d56330540820944c2098cdaa05cd05be160118148f171071e976a34b60e0ab8805b705a00e0034ac466c1710f0dd4b138981e0e305a4057e28801906814c4392d57ce2783e91ac6505840569826c54bd3faf082e78912a424010d681056b0552a2821c9e1568821d14698140aa071dc2054e053b623231c1a4cf591785c5ca304a3024a805360520464020b8157e1e0311acd7436800e17c052205001904a1d543902410a2db4e02b86dc8af050304eb4c25df89926be4c4339200666090193804ea04d1d9282c5e6c01421c2616920183f619e104cf04b8ce3107b292cca640208e780d4923518b04bb0497a82244071a0a02d155dcb378a5c1cd26049b048478ed36a656969e020110c8500929416d047b046f45d88cd4f7153798b223312a004a8845046404520c0438452e803b8be3f3c3a0d05e40340444043ec8aca17348f4cf361541568834023049042e0420140a8c2069b598442bd52297924846bb0418040407a194456289a0c0500e49aa95724d3a03fc03ecd660b506a0e0eb29291f08d9441610d403de03d8a85c5b971c4ad0c95622202882a1271203ca03b740008959b6848a90bdfe66220953646703b0039d73209a295932c0ca885d60d4260d1e250395038364b80d0ea03d38c3934370b05f02870c037f03660192d18c1a6806268e452a61e49771890367034a530a00512586e71c8c61f7aad8701842034e032f3b188341f235a08284876c3209c81e5d0331031a7599178267eba4000a04c86d801049f4031702ffc23a32db091409e83d458904e661721502fc02e730ec350a1d8167a8ce134ab50226900302e102cc45345838258fcc51b0ca87479a4023a602c202bac2cd26f86a2a44ed213098031195810202a502a0353094cac06ba38fc2ca69343b141c50028d028429a71008366447138650e9d5c89b288c027802650a43e41111ac0138d48413eae852fe4502610246269140e318103a71994eae14e3ad448e0247022d308e5988c153a5464f31864506a858a802290218036c11c3c730fab5ec03261c28c30140021001fdecbb08b0558392001044730e8a68657b01fa01e07ca21018045322d481140f65bb8ccd2301dc01c98934d6f646bf400c62c8280139009be301c101b1559174aaf046a112026889540e381acd01a501990310fb11c27f078c6ce700ac1c805823018d017c0e61e3d22442e060d1860429d1bc1f1b017801601341cde488188210a49e201163e470af015f0146692896c53053c0461617492a85a83c9801400130b44626dde0e289f84b3988020d1172050121011c62292fb88aeab6a1985650055501401a010b00fd880449100898edb375fa266fb507024400f200e1c1214ecd511346211adcb0222eac11ce00d900c68032559ec05c349877c1a8601d238b4200bc00aeed54a93852590aa902a35244aca4351600a400950f40f4086c346215d08d032281ca9d620088007a1c8e48a542251e6fa3512352b9d8e090007000610a3d9b2133624030348204ce44999c8e005400474a2a83d92bc611c595551c06c421ea38003a002fa48d71205a0475c95242069b85ea8032001f0015a19e820f864e4c3258607d703901a1c500000000817d129a64b4cb6e2a80ec451a0b0481
  | 1 => 0xcf70cc5d1705640a1c18124248ea83b1e1e6cd30cdc0cab583c9263681c846ea3c04c9c17235b800cc20c938389385ef007a10924728580077806d60ca80c792946699142b2519cc491926cb84d26210c8d0c5f16090091fce06d37c9c6f46a011e12480c700c49be8200a28bd9ba470019ef55502444280c560c2f0b07c548c4a9a91c64b812a7331054e20c380c1a6135aa968691b9559c421548696640200c1a0c05a4072b261fcfb0135aa81099c00047e00bfe0bed21e8f6471a53a112cc160930a58848e50be70bcf62f534602c1c01889908c89c52a3de670bcc0bb6146ab9a2913c87426390441c6e41189d0bae0ba229a74860e68b35b34640b29d107408080b940b8753222159d49668518c4dd4a20868972e0b760b6f8147eef5289998833e1801029364665c0b600b5451a58a6d0601003c261a450271f2b9c20b480b38bb328d90803308d0404d224d6dc4f22d0b310b18c60540be8c82210b38fa3e01532dd6f00b1c0afc095e234033c0c0a054209c0f8c1f27170aff0ae541e112ed3d93818eba18cc12400c5e600ae00acd40ea5c0ac85bbfc3b711a1643724001c0ac70ab369c523012ae55a108602d8fcc41a25230ab00a9489214211b1944d2956ceb1ea4c6892560a9a0a781057cc040a813295a68823f27134cc2a0a810a5c5129432b754384422e961cc482a879b80a670a42b23ab98926e6080805450652c911d1f50a4a0a2cd2d409bb0a6ad1682c2a7204c50524130a2a0a16bcf654113c564c970108a34e8389a3600a1409f9a840246e4998914153b4da9132264cac09f509e4d259c076125b1d1f25a21c80ec2422c009d709d0e985b93c921e470c063242014c61388309bb09b7d528b422bc3a25430a8743d940c0da1c09a2099d145f65820aa44847a9808a74b149b6300987098345891de7d01901363a36820027c2fcc8096d096922280a570bc76b84cd533580e4309069094e095492a46a0cdacef24b6c4915a3042005b0093c09340410820d0f19c01171ee6d3230c60fa60924091743259c733004c88ab8c8228c47bb176109070900c0d3b1a0aa5a8a8f17204c5e4524255008f108e3085138a116831c91e726c35c807c630608dc08c552e8406040161a538907a39bb5e0c52c08c508a9a1d00ce4cb18d200180be31130e12cfd08a90892732a40e77022583e0c851f088319a5c008900877836c878002e742995c13380fed10b064087a085a12d20e83802960aaec0971385dc697400861083f6c96d01a8403037690682f453bd42c81084d082028c0f40962008b05d3190ad20dbf54e2082f080b46097158cd31abceb1f088a2320c1410081507f02283698516bc7680cc7482786843093d080007d19ae886608c0878004507519911e6877f07e707b60482c432ab41ec87b15d0bc150bc107807c807a126bcdae2f61804f44902050d0163f10a07ab07893e5395c44162cac5812c2a1baa9421380793076f6a6000b641a8b269941775089a4745900774075a3ccadc7c3d856904c0342202825a067307580743f238c867551818a6098136180aa58749073b072ad6ab441c9758058e2150b1c26823ba51071f0713c02633a44e9a32372dc1c858b0644d00070706f80cc72091c842c55c1328976a35983a2206e906e0ae8e87a13325729201516854c8d8886d06cc06ca7d9cc88b26819c5402201764d05a612a06b606ab5620bc9704410249295f0308ebb699b4069e0690eece00361163011210017b89868cb6e906810678d916a54887dc694224684837380286b5
  | 2 => 0x137a133d282a4c9c4305d42850d133238cea03d113611324a84efc1a264c019055a003619112ee62134a1305680850103cac8e6693d5acef43125189132a12f256301d5c117fb35c8143a0a2ae000c03130e12dbc9204bd95c560e2906d3a024a0a1619612ef12c7504fe4f9c1a41a7c8ba01300345aa00312d312ae90534917e88850fd2f8c20e01335ae0212b4129a5c848b6d5291f0f6013b5482a54a0408129f127c73200d1c01030ab88c5bb2c1ec64f14412851260506c3031c4ac91f1ae934f0e0b43260a126e1242f884061223174606054af96d8cc8a9e11252122afa18e8402a90db6500e512b75525048a12361211e65365484f11b41810a898b2306e0b87121a11faa6c5497cd8212a2a49309281264e5494120111ded160861955324954068f51e2a8cc342b11e711c3b6cc6481806964e209108b763b149a1d11d311a4049c8784079300503b23580bf028edae11b6118d6c61aadc8343823d8216150368b471c0119c1173da0e0e0b03c061d324b170b4c82f1628117d11611da8c4769b9a2ce1401631090445c302116311474268d4541bb04d0db89522ab640b92221146113051aa25ea742ba84ca45198148b041713112b11176e30b31442954b9481c708c9ac4a142b11091104016ff7136c5a9b72ce8000e091a4600510ed10ecbe90a28170a0de8b014d45768a49207410d410d1708b4d2d2522d4400f349280d0d909be10b610bae26623dfa1254aa11d089c0046d2b158109d109f2e670036102ab71850887d89cfc400e3108210851c0e8b391a5b0992e17074428584e645106a1067394848b914060b6ac2b5a64669b1d4851054104a22f3843c0d038202d10879c0d27c30dd103c102f4b30020de4167c06a4c679f010a103b910211015c0c2b2a0a8de911d1f2c444b5520666210080ffb344aa35481c4781c89114ca3783986a20fee0fe33c13194d26813d24432cc222d15a805a0fd30fc8320c83c1cc715b64cd533c0e2386a0910fb70fb132610ab10fc574638c92710ed02883180f9c0f98903c53530f9d20946cc2ac2c3040cf030f860f795b2d4c40020916c8a0d0923e7da6c9270f640f67d3091c68377b2cdf20f26192c80481000f490f508916da35e664010d26c021c818195e320f2c0f3a8dc6d0126144c67f022927c98cb229000f170f1b21c02656b11000d99e17c1a10aedee240f020efc41ad4885130240e23a12966ae0f93d1c0eef0eda680db20c0621280497320dd3c8d6d3e90ed90ebf825a140458e0f0627ca46231870907990ec80e9c7884004210112a45853aff3caf8ec5120eac0e8470f8342c4b0d522b8b0588d314828dc40e8f0e6d21c36472951c991fc21899846a6322c00e730e55418051e5bcd64b85ae712818422934380e580e3b1107a6b84150567b4ee85103bcac89040e370e28b880e66673ac56bb070f09910051a8400e1f0e0c5e8b140865c288c8213489e7923875320e060df1c803ae178b210394177c10c824d6e8490df00dd430112a94c06560c38eee052b178297280dd30dbd00ae736cb2166ab1f95088110cc984460db70da6116d0c9a479d06e2289072653822d00d0d9f0d89413018a09a3f838a96cbe54e654034450d870d6f0b83c33c14004d1ee4703881e8bb12a00d6e0d544e417602089e922e918e8171f5602d410d560d37bf880361e8704a000057ec960185b4f70d3c0d1c7a351001e6e1053a058acbea1118f8c40d240d013c30a818491761a8c24d17c626e09a140d0d0ce480694b0e832724217e9604b15cc8534a
  | 3 => 0x19e019cbac6201d38ec05048431dba0c6115aab519c319b43aef20a253231723c4005f0d0cc8e09819a5199d69a487563bcde3009452582984020cf31986198af32dc4eb24b9408d00d03a1059049522196719727152aca2dc46bbc286a8515c2339041c1948195f2e033244be2e66be81f4491840c109011933194118c46420903a4361872393d969c49c1c1922191e829840110920308d3d47ac66e2dd4e72190619065bbc12aa03b930682402c545d442cd8618ee18eb292095ccad605805d05f22134293a1b818da18ce5c601e000c47a210209f61ae5228556b18bb18b7545eb831a24ea7c5a980074e1d904832189e18a3eb903cf249af83000009c2053610588f188518874739486cb224204da0c0b5924c4b9f92186b18702465da1090f15c264b9221056c0e0391185418525ec11671c424a008812ae18a31da5f711838183a9e9d84a772e84003214229508914badc181e18211919d5290749610e26260ac630b29cd0180918001112a0070f01a2e4ee6d0fd8e0f4590917f117e50ad20e04c2cf04b2d02d71b91d00e24917cf17d36ce47726341b4bf5911a08498284a40217b517b919b0c040762d86cbc24d3aaf09925104179b17a1712960087d6aa45484c28df600151a8a178517832a624801b8692491c595337446161b2e176d1766068da031602ca745d942578a8dd2583217581744ba152a004a3110c205cac1f7b1ccee2d1740172946a21cea068264a8181dc3057171991617251710c91b8f0223841b59366410d9c863e0a0170e16f5e4c1273304c0850a122c5888db2770f016f516d73412fd3223050d44c9ec024d9c5a62b316d916bfb0c5048b2ea70f4c0338fa541118c0a316be16a87422c9a0b31a999883d1141e48252641169b1696cf961a6de4e6748e2061e0901a1802311683167bd88702c2c0d0b9600720f539192e440f166c165c3a1b2003e080a6d185c4c5f41b79582e165716403c02104c72101c2e40bdcfa005eae150163e16242d1820c38d07ba50d2679f1c629041a81623160ba2856380912fa1ea4c7a1c174e405211160715f5dc202c68a29769c3208c93171c48823415e815e14b8df48317ba1d063060023c2801c2e915d215c3a1812088f0489719566add74073708c215bc15a50e40d8111c4e0195e1b621cc62b07e2a15a3158a020f4331113aa34e5d60b4caacc41c11158e1569271e82604860481c98c16d879395b6e31575154e080e8625e7aa081e73b149c81051f4e0155c15335124089fa2b2086da65137404d05f3901540151b90e91b05d525d0e8061664aa08ca2713151f1509913adc7cb5498b7268c0220308966084150914ed2345906570b10105d8386e0a0f0a9ea814ef14d290c3210ee90a9b466718dcf00655249114d314ba0436a1e45c452cbeeac15a0982b8520114bd149d460174492198450b98e681b25c66ba3014a71480b2820125124506f80d5dc6d269a85807148b1467530bcae0f0b1613824b4150a074a9cc61470144d3d1029594e239354c26e1686a11468a914541436061c469e1ceb0693a8e33901c3044168143c141b54b2170d0b4406c1a944e872801be934141e1402f9ddc0a7228148e5022036585d3e170a140513e8a0b26c044166ad46530991ea9e19108913ed13cd0b548361708b5c1060a3309c867023af13d013b4c5c1617894485f6a182e960269b6a01513ba13971380ac31d0403a94ac1f03862b9d444b13a61378259190c3a16240044a2a4f245689b9fa139113581a3c8600a8c32188e54139c74634da75
  | 4 => 0x205a2045053d8c894283a5b07a801166b558584e203f2030ee592302ea93003500268cc50524ab4820232016bce018acc68147a9421d6713182eb052200c1ff900cc87192a4e8c217d327006959143d61ff51fdc0968e063111e8b80f2851e9466a154631fdc1fbe7101f5c4c568850186fa083a3a123ade1fbe1fa84b573839aeba4a01a400c3c4104535961fa41f8ec08cc0d1eda207511962272a1054f82e1f861f781385cce4699da664285a23119260189a1f701f5b489a1184449859d037254e6b9321a02e1f591f418e20098e2a456168515fa641c0a292151f411f2694012eaa488fa28862f25115956051721f251f0eb12c6878b8c42f144cc29607011b80e31f061ef7e040ea79671999e31b9d148608a646041ee91ee03702c1969f181d8bc07938686045a2141ed21ec220a0438178920eb64e57b87c064d71091eb71eaa58e2134ae984a31a870dc4a1042a4c651e9d1e92a4836bb21a2c44c113548441e191b8321e821e7b768c07e1c01971c40930c80637608c3a1e711e570406058a67818800bb79ba54887263fd1e551e41b833128159e9e0b146c4493e820415481e3a1e2714c0fa2635590c35a93e04598a8643c21e261e05099908864505cc80f224f6790aba136f1e0f1de627db84e480180215d020711a7f63bcca1df91dca88c4ca0c4e8c4c01603131f0b073313e1de41daa02c0270370489929dd2f90f8849666561dc81d930218ec27f075185b2dc703500288e2a41db11d777520984b109b840a0a9547a4e66079941d971d605b6231176140593424198e8886a682c81d7f1d44a20f55a4538a02825ce02a130465d5791d641d2b7958a4073c806d6484a25978835e80911d451d1612406aef3d268ecde93d9410028851021d281cfd719b04d61b6094ce8660e92864172b111d101ce201373aa4c062660ceac00158369d18b31cf01ccf8f2a77aad5a2236850c500512818c8161cd71cb5971f410120b5c4430880aee2d34832bc1cbe1c9a1d00932415c8b5cc623b48cbe03348321ca71c7e9150a905e85282616c2f145807a5389c1c861c6b6e1643ac096fb7b190c93c13c60000421c6b1c50a8c05229bd08eca5553ea91602d503521c521c33e8017431249b0f0612dc8ace5b24d0a91c3f1c139100c90a04438259667b14d4db243d861c261bf887630979061a60156090d280f8e51daa1c0e1bdd9960a0d984663828048c57227918c7561bf21bc7afd023c31a902c0f000bc414e16d42d01bd71baf0703cb4413fa217878b414ab8001dc841bc01b924274028ca2470395bd0b9c434db068681ba81b74602d09aa4f05b1028e92761590ea46e91b8e1b5918c0466caa11a3d5e53eb11311c24c221b721b41e934b0a816a9c84710c94856691617281b571b2a04b1b9961a0d981ef24a0468e05227011b401b0fc40660d19c814a912bf19224621e312c1b271af4d0a92740e81e220d0744d09914e0dd721b0c1adb29cac7a192944e5016052816696990a71af21ac15b8a44e142900dba24259a0eb46bf0401ad71aa62c4589992ea603b4d33a3444c150f8491abb1a8df45c6f24138ac1c00a22109b8c65361b1a9b1a7b18d46f7387d1a3616528000c38020c961a801a61d108dcc94711868d2ab5223418ae58621a611a4b24b920b6df1e8f18d3424d48202130871a4c1a2d0680e04826aa601bc17719a5d85513a41a2d1a17d802b303e5d8f54e076944f818260a201a0f1a00a40dac7641ed26e41bd242019a10981b19f719e85a041429c05375a2251bc9c627a80014
  | 5 => 0x26c826d90383c4c010d946dc9c582b37e924a82226b126bb6123dd461220b8201c9c0229e5db05de269026a73e1d3984cdf4a374c142824b220358812678268cd4837288120d8698083c0937cde07063265d2673a0e235642600eea75c1cca1b195f010026452657113998ad1600d84ce2c4461269af07a1262d263d8343858a3a3810c370987870c547a50426142623aae04165b212520b45163a984c612d9425fe26059c402490b94a691003afd34b44b0862f25e625ea2851e0f27048c07897840f048b953e8425c825d5558f44e9c5b3640a2a309806304819e425ac25bdd40f870188b5db482b3038da074220a5258d25a8d89d432818e9d77226621496c70220882575258b801a077832c867126de4f8068d1780652558257479b5046b588c1e648248ba140313c18b2540255704090414346f9bcce3f2f9e2cb102011252d2537c68023a12a30050128659858d4cf7a3e2519251600c5940a8c90c6445f2a63b1712e193b24ff24fc09c3a843634ca2aab60c079490b15c5124e524e250a398cb17b830902f0c4524e042cd6624ca24cae04c8c8aa0f39a580f2333540f00618524b324ad56fe0128c04012e1a8016e951ba7e5122499249288ae4e0d9d0466217150b170225b88d6247f247808bc2e1b64230a65734150e40b9c918a2468245b907b1064440d22594780ed829b7295862454243d4840602cd848453227b38bd124b5328c243e241fd001224ad95e022107e6d53124a0b95e242524033856e810a0d4a615878907e7482958e2240b23e96787c201d7588064183818ee20a1799a23f023cf960d2a550561d38c6872958a2a96283123d923b0607d07a0970040c99e82581b48cfb73223bd239b60526729a8c86567852c98001717889023a5237f40105ea4382bd1a2bbe4a05b47100e49238d236387515cc223280e1830aa811cdc55a1c72371234bc4166984980e7db80ae1927862f1020523552332832b30f064f2260f5cc4460b990c1970233f23159e0aa5a2100d406121854a55cbf01e8e232a22f61426c6e68421400c6199110963dabdf2230f22dd7969b0944cb0ca218416074aa347315822f622c1c017288e1c8b64703ae81731c344918b22d922abed445b75b28c481100baa4020c53a1e422c0228d43447060320517edb8b98e1f4cbac80222a9227211b3d016ac20144346082da853568b9c228d225a03a0585d76225f19e447a3a080cd20a22277223b40a4b101b10a2e2c9f4b44f24c64d1532261221d850088123974ae093a5b67e5828950d4224e21fc4e04080925b048c831bbc7e69242b536223421e37951a5442af0403c822e12994107bac1221b21c82c420d189da28792d2bd3207420d704921fd21b110ac1f4e1d5786e2cd52e021a288611121de219cd9a9ccf13421d7822250220e419e086c21c2218223324178e53c0747d4c9b8061a43389821a22170ac12db6508fa7e2541c52090e4050092218421584eeb6232bc783160910491c94104ce1f216921408ad3c5271140e62c300c2a906abd1093214d212925161fca624bcca05a88c02595a0314c212d2115e51fa50baab4b89810601ad044434165211020fff2e435125d21e0590c1a4aa9024e162220f420e68914a9153a93653634e8564a854c8ac020d920cd5aa0187e319f0a0ca155e6814a0055e120c020b0616a90262b67034896916cd894183c9720a2209c4e0112cd04bb7fa5a116c930da04000a208c207c4384b4104ca276048c6b43ebb158817b207320601411a8a0da515867a9ce475601aca618
  | 6 => 0x2d722d2387a255cadd22900c5805a21000dc2e632d552d0b271e24207a70d67998c143d7818828862d3a2cf4159b0f485559484a2824d0a6a2a215342d162ce2ef4bb5dde61638a100300a0209c1c35c2cfa2cca64f873a78121b0198a0704105e8e43e22ce12cb2c0d8ba12bc060cc41920456d02d1c1332cbd2ca17299eeaa5e19d72e0964101500a608c12ca22c8935a38554910d19d8c248782a667086032c8d2c6b28a1206854c85384c516d985aa362c1b2c6f2c55566f260ab146ed068900d1f00ca812592c512c3e045a87977a70c875bb856060818534882c2f2c2e7b21dda8e152f4f4009a024516a908002c112c188d381e808e96f3717242215f6120088c2bf62bfe52c65fa61286e4028c3920094c6913f92bde2be525d8297a80c185c0c82296053c1e42362bc72bc80258c4470abe09c0d9a53a387501862e2bb02bac60813924676d0206975a44da80123dd12b942b91227008e5985d1d3dcd87f31866a062022b7d2b740047131a59ecc00cdca8e4e124123e332b642b583305c4236b41848e8cda0bd4902c3a712b512b382582860934021d20423d59a2c3f9e0ce2b342b22dc0e91d38d07a26823502e0c425059852b152b0e1c5f551f15248673a2202280cac361882af92af741b2d372238c84d5bc442c0988536a202ae42ad641a4449c47044a88ba49ba6338bb15662acd2aba241a9ca6053b0604d3a16150da4419cb2ab42a9e67523068860a643a88a5c39538f113852a9d2a81d82751182c18994005c882e2d1e6263f2a842a65a11a0f136180541f0ec5a0e49a5da2e02a682a506b3d5983c0e1590200808660331aa0fc2a4a2a3bac480959ca33f25d5335a48620c409202a2d2a2306b136ad56a19662584e4912894e41192a132a0849e88d452718e070b406723a90870f8329f929ee70d5cc4429081d2e0b28309b52b6c2c129e029d5444ad8581e1c9681b32125a6a162211629c929b7e205035d10a156a005f2e8a0ee52291f29ad299ec96d56e1b0109e091282a1184dee4076299229840b9e2b32e104e415b44044451ab91aea297a296901364147860aa17a5e898ea871e114842966294a040b10538022d1f0eb70ab8c4dd52a0c294e293090d54d2212019738262a221dc5ee204329342915151e1b4225944917e0c0e43d8a4ba2e0291928fc5074583b6c80cec2ab89a2c0111d112d28f728eae678fc6a1c371999108300946348a40628dc28d1c63290b58e806ab8294549487067150728c028ba512487a9c88ed92686cb60423550045928a328a199cae483784106f526140b64833cf80a288e288608301a0ad15945423683c5c526a2a8b02874286bfd53069169c508400224b84e8230f3bd285a2850d62a6a8015c0725928d5143e8a2f05a2283f283a292a61631b198b2590941a1c80c664c2282c2819100534850e8a1a02a3f8c27a7131c5cd281127ffa4802c0aab5bbd05517b91f44424025a27fd27df8de0a1990480621062151264fa5f0daf27dd27cb89ae53b1e86c713a4241a4421592884527c327b192d1ae440a51cc0d2d0c4133f0a432f027a4279b1ebf0f2896ea4c066100d007611191f827872786a50c8d9f20469bc95a233200c3b160102768276ffa0a548c47caa2f304f5293318245508274a2759f94c4a708381e5c70432b5043c5e0a102732273d920964765100c8e969f088892eb71704271727263328b8d47a301613c0934428844ea8cc26fd270bc1e53a412e36210a2e1041bc50895eb526e026f5c56402a93d98571d1a8b3542c0268062
  | 7 => 0x33cd33c5018030c8c05c76b4aa67cb353aa3080333b133acc185247998a0795e1e6a5382251a8621339a338e06980ac4429ca6869947e521b9615079337a337b64ba9f6fc18ac01e1b00408034413de03363335d473c1011a91198153843ae4e46e623e8334b333f7ccc1510096512c282136aafc68ae531333633222178004424482fc5d886631b9b95c0323320330512c5388b0d10808be018467472af5b24330f32e40212400e0d028e81f5a99df0706d315832f532cae603b0d8e0c43c8801f442211e3b413732db32afc46a9192683e78081b0466699540873732c532922044a703a88542699f9b48d41158ac8632b2327151124040d07268482ea59faf238985b43293325e3d43b4856bc761b082300a5a843012493275324794ac6b348e69c0e96a12148b518437023258322ea986d0083ed989f4547827768102660332393218b93942e06b2ed52940c43c1e14910a46322131fe163b05f205480994a1c0b80cd817864b320631e383e0c060ca547bb86c173b9524ab000731ee31c7918922002cfa027e4e64d5fa9004ed0131d331af39902fb139011c6a0247c006c2fcc09531bf318f282a81295411886257855e46a2ea759831a831720041a912e8961ae4ef1e144d0760e119318e3159cc0a15a500a7d35232352a1a9f4824883176313cb0880b1509c422f34976e46ab603cd04315f311e2b09fc21080450aed0d402d477bb8e4131443105d2e02830d7288f85211b55ce20173058312730ee0a548b01eaea70bdc5a370e414140702310e30d254c8857008cca7628b23728b7532581430f530b52542a44449913cae9a9d0b33b26c825130db309e4b1b9225a07a21e010844dca4781c81630be3086db2f808a06e1f92120503b55e11402dc30a2306ea23f322716e0a6115cc04898490d51aa308d304d812a04562e89a2017cd4db2991464cf63079302d83419c11302bc00170bc62ea4e141dee305e3014668a24922147389f9170c82cdc38874030462ffaad5798142c640421028063c952996b8e302b2fe01c667609d8c08959c38181f22136762430102fc73e9a6a9399c0684001458420623d16bf2ffc2fa630914140523920ac4f2c9eaf85c2dd422fe32f8ce471848129b0611d1a0e135ec6031ae02fcb2f704c97223c9122013930685d820ecdf6422fac2f59ad24867c374927d450ca19038896c8232f982f3941d4c04344901162aa291eb43b2fc28d2f802f1c6288c942381d0d92957134bcc262b24c2f672f03221299bc6a600ca34de56001149f53082f4f2ee65465600150b6e6098a8a97faa50819722f2f2ed21d5d89f05b10f48fa2826407a0ac08302f152eb82517dcc401b1059a5a28030bb64af8442efb2e9f88290edcc6a288747706a103294473812ee22e8342920cbc486154e3b86d7301978aa2182ec02e7215922e74991def73e8285109260200842eaa2e56419848840e3702a69864946b7188d5492e922e3c15d8096cb8150d0862237492054ab0d62e7a2e200f7422584c9e01828083d92592613e3d2e622e0409c1c61865a21a25d60e21c3885ce5522e4a2de8a3d1a9740900928a100e4282f2fd68752e2f2dd16e9acf40307b0122102500af4580fc8c2e132dbae7421a5da0a1e838182c84824f0613c52dfd2d9e1403390345671112e25446b89a88e4a92dd82d8bfcee1d6ba445ccf30110e2141b1a23042dc12d6fa97194870f140005128c6a4830ab8fea2da72d555632dc90ba128e80a1c1216e416531592d8d2d3923530a45865c580fcca4f0b870a127b0
  | 8 => 0x3a473a3eb26241da6227235805992c049d588c873a2d3a2466971330525d002d8960e88d88827f903a103a0e9744b0d0507e3b2a4882462bad80444539fa39f01a90cbe140242642a50f24149bd1d8ad39e839d1120d4002c679200269b2876931829dbc39ca39bbe81cafc4ed0713501561101a02f0e82c39a639abd6fa3ebcd2ce6542280501020d0112b1398d398f8d484632b88a4a9260b6b9450755a06539733972e1198cfa2a9444031ae45205542b9bec3959395e448b4da81953075822309016e22c00873942394120e5d011e2c71500cf022bec10286abb39293924120d84d0e096c25ecde2512b1d283d213912390904598570a05c7450ba046a871b218a0f38f738f124a5c2c8d38261e65b1a0d2704318c1838d738dc51672bd82ed262d9aa189405c125182438bf38bfc6c51721c009a2e0382a688e1fa6551338ab389e1da0810503d18122c05e7e6abc0a66d538903886f158c09929a4d2460aa13664141b0da8386e3873a70af056d76da752507005282812188d385638584d41d10580703b2322922af86e8f0494383b383fd1abd1889d1452140e04223340e8ad6b381b382a84ca6f87387d183b381580704380e6843802380f24a0d24df34a8818531f0da204a151e637ef37ee87310410c500c829704ebbcb28d731d437cf37d9d496688a5d6e67312a6816358201904a37b337c1107c99433b5dc821ad02660c84822796379b37a7d1e448b80b1c19800a11b2477083866d377a3793c111fce4fa5f0a4e36ea000a05203581375f377be636929582561a0a018169685c8965a1374337601b4e31ca95b00c78c4a1c6316848f3073727374a1413ce96c1505a2fa9cc21600a89a450370b37332a390fc3e04ac45a5586102c178138a436fb370e0c0135040e530004a37e8ad3e1a4dbf936de36f63659298b8aa2b0eac8a45434444d471136c836da30407217184083b34dbe8128a59f0c4436b136becb84825924b0cc0830697ca6520f11e2369836a2b4286174864c225543d19c0a78329d8a3680368700672219846b2d89ef10d1642a945216366a366a8c8806501c52c05b5227e1abe1243f043650364fb81c6aa17a00d42303c3855481cd2adc3637363415060b02a392b53a6ab954e554294884362336175c11ac02a0c46280036a13cd0d33913d360d35fa849839205c8e00e27a63469f8160f61035f335df2dca9031334405d6d0346f4e0c9b8a0135de35bf1888347208811e23e3558a8d673ec1c435c535a5945a69026a2122ce43a190dc954c8d1135a6358f4623f0dd22ed56a2a8d40b204412291d358a3576d3a0d02a70827d270c4f03d1856c8258356a3562318e27b30935bc768451c840f0c840893552354848164f0ac33a24a037a090e13441d946353435300c6c991dc3c1c3f1b31326822c36280c3519351af6511596d3a0802908066829084f73c034ff34fe8512905a2d0544f778ec6e2592d22b0034e134e7fba80ab24baed1040014f44914110eeb34c934cd1548c060f24339d0e2b035940d38860e34af34b324557284781f2033c922897886c05f0c3494349954ef2272b00297608b0095890ddc6817347c347d88d20094fabd0061260dcf630140fa9a346a345d46209c42a041808a299d43ad56ba755034543442516298026a320b182e1d079d81c5506434383429d6642436c0e6851b288b5989170962e03420340d10701c323fcaa500ec8ee14580144a77340433f5515542233d379941aa28bc9c0280468e33e333e277c1e198b36226cf803a0c444c159110
  | 9 => 0x40d640a380e820f468b4100a3b15d40b170acfe540ba408d50716458822f19de830a99a23d50a001409a40788fd6c2f440237fb060210909bec4000f407e4061d8c6616199c8c05b0329961860362e244060404b3b106bf5a2012ec7848f040259bcd008404a402e42180d0c86e1452c1da7d2e36102b0d2402e401621228bd0a5f11b6cde1934074806e090400f4002f653583a1047a5f108a82705c3a812083ff73fe5940c89018a9687b469d2767e254868413fd93fce5ae1f87076b4c128a11c028d09091ec33fc03fb2064abc903a551981f0b1016e452aa61e3fa83f97c0f31811a0c50d2a0704c2ec5e2a62953f913f7805292758d400a91ad2c6d0a321fe54653f733f62adde49d6c3681640120022213815e83f3f5d3f4810b0c84f02d804e22d0f07807123e81c3f433f31e334891a4062c3e11c0336c42b1530143f293f16ec2f2497d401114112d05a280bea64ba3f0c3f0098025778869ecba4459c8807194124433eef3ee9515d703f7521142caa2086c00a92c9c33ed53ecd1510f092be0daa0ce0eb0d68417215533eba3eb5e5752a441691311c0a8091b9e84e06a23e9e3e9cc0a33740e9f2610b0f4cc0b3140c1a743e893e7e998408e2880018e72659e51532f966183e703e641c00450b54db547462bf9a84a220898a3e5b3e476c089a4b60920109836325948565f2f03e413e2b5236280b5ac8d0c3acc955b4812627383e223e164974397c2ed58c83a40ac402910a63543e0c3df880dc642f1101c1247a218ad06eb61e4a3df23de1124ae83c76031cd0e13115408934a20b3dd93dc5a1d27a503a1606114e25018d84a979ae3dbe3dac8f2910e949a2915650c6a602b45c66213da83d8e815080e760a992a03e8b6b1099506c5e3d893d7a0f141f45069abdae708bc028f12100503d6d3d61dd1824d48d604b9522469b0b6217b0603d4e3d4c6cd839bd8f8ca0a802274202506117533d333d33b870d21913cb6224448e2d660c148d913d183d19a0a88ec56c05474b5b55403a12aa98a43cfd3cff439b2558817e114cb440d8a27e01a8933ce43ce20f169821d8431790e0e063dc243c682f3cce3cc619a0029a09acc701864f3441f450287e3cb43cad01574784c8e0d88dbe00a873231c26303ca13c8e21390a01f44a01205e86d4ee02817c9e3c833c78f41ea94f0b81b18c09211680c4764a613c723c5502023581484003a3fcf5423e17abe4583c583c3bb81ef7280c848a0345e00856935965543c3e3c20e3b122ba33820468184c9c044c1ddb873c283c0380a35ca4860f20186750215279709b473c103be90ae1405074ec1534a5049bad8a124a893bf13bd34d62a63a6c72c527128d5181818c1a583bd63bbc1b43216192359669248c469661c860923bbf3b9f6880dc8844c890ba133f0167a3326d443ba53b85e1283351266350d416578c8e88942b093b893b6c346e6d3117c1d060ca91020ac826279b3b6b3b56d0264938099d6ed72998b645b64280003b523b3962f060814d2019ee990d1e7e328fc4013b333b26d558a0a4a676b2d900a05d42590905063b1d3b082270dbb0b0145200cd83204d4cea2dbc3afd3af297c63249898a967f48298532747429003ae43ad6984d2535027488d42792cac2690976233ac93abe7f010ae814e8d54400be9107e31020ba3aad3aa88c6335550bc5a318521c8a0a243248a53a943a8c4e494a0ed027a1a0b0b615b107c8521b3a7c3a7104da9a1a0a10e4a3f1244141b5cf09543a623a57388ce8743929c8828170168b4616166d
  | 10 => 0x4747472b39d69e36128f2f6444280149ad408091472f4711f07c0a32463201e00381f4c9190cd40f471646f45098e54c4a1cb40ca76208b295630bd346fc46dba34133dd3409283204b6c8008af6438d46dd46c5c8a6b0a279d6ce54174143598028312946c046af9a53aa562ba43621258c4481c05108de46a546971b0dd8c51650d5a06432032ac1ab280e468c467df214004f0303d3d80d6ba710ecd02821466e4668e8f767085b652032140018a6848ac749464f46519c700d398657cee26186b246398821114635463723799c6645251121c88462913a98c8ce461e46180011ed6a065988d0f3e81094f826370f4602460003e330bd56e00f886c144b00a81f503545ea45e506a96341b032070b994694b845ccd07045d345c720550016e9e8ca039e8aede1021434fc45c045a71310008305f0448e6c2fd66cb20bb95045a345902807269f4e16789cd2788940a1e10161458d4571a078709d40c130225a870f209e2ec6d9456f455965d83f0aba1e05239826407505816ad445514544893dfec84c07824d5280002733b8550245394528266a7c8615000a1ed1918178c86f95c04521450b60e40904c83537138f13f23136ca08ac450644f443c317222c6e3a609808e0c9c190c51544ed44d808dc43c3c2a09493b703883439546a6c44d444c0501e078652a8a5a80ea1c0292553581644b944a524188f5b6445e151d36710848ba21aac44a4448782811a138c0d45a0547a65a853e2a05b448e4467100e680c26512726edf01773910ec8d14476444ca164684a45370846189992953a88c78944594438e44355dee22b168011b0a0201954a85444394423c996b0b9bc1f65052661484442601ab2441e440ad2879392dd0a00630d28642900f4ff08440743eb3589412188614cc98a56a6d67398b22643f643cb44104a4c3221140439af85a2c592a97a43df43ae2d0d04d820077868d270bb02cdd0839543c44399a6495a33524063f048b42504898f800a43aa437d84906e6ea60e0b05796c911118d164f24391436413b81e03099406e66844e0bc260bd90143794348f449c1f8800c285103a21c067673978a435a4333a6c7f0851476730b49300970ea88043443414318974ba6230980141d48245198b07eeb42432842fc3a402075b380d895859dc9824875266a431042e332955a012252cc58482a85e895a9302642f742c686540d9926306a0d79293246c98791f042d842af4ef1348f598f5260900e4b008660a59b42bd4297f482f72c099808e408480853b447e71242a4427df2689e030a939c000995607c7528026d428c4262340ae488273c228543d11974c8438d52426c424be0966bb99a55518e0f60904464a82e314258422b100500b155a0b20e4eeaf74a285e0d31423d4213279101c41ac5d669984ecc33c1280096422641f772b6418200b0c4aa05098e68f34b3954420d41dc1648b0da490171e8e1360f0526668a1541f441c102a2611f1129a64bb85d1e80ccc641b041e141a131102429814d4504cce65a563292aaf141c641889a0c4a837c1d46236131b47c03a0198c41b0416b20219cba04589c0c579a6140db0723c341944151e2b370ac025b36210d448341fca0499e417f41344083a010257892399d2454ead8866d424160411c8f1b06f7ea9c904130c4a90011416ebe414641040ea8d68411d2387261160962a629c18c412740ee79482d07ccb1c37c063512d822463881410c40d42a37630b0a48576214481cb4d5a7809940eb40c3ccccde118787c9f23122214e20180601
  | 11 => 0x4dce4d9b38c153a006cfc732c61c2c1bd82030894db74d7f1520cd283d89033068dc30178256ccc64d9b4d69ba81748e149119ea416c8a31602e46014d844d4dc488a8861b240e54337255688452b18b4d6b4d31eb20038984862d9c0457d8743a7952034d4f4d19074043db21f63760c82fa420dc00c01f4d384cfa0208e1003a713ea5b9c70ef5c18cc05a4d244cdb04275d025080cc223a9800eda73b31dc4d0e4cbf90381484c063331c4e47ab4b2f14c0414cfe4c9c801b4088110025a27ee03b37ccabd2584ce54c7e70b66240989702a68d489d1f2748ad514ccb4c66528072e22e25c325a94d8c1941121cc24cad4c51f653f0c2de40ac8201a8081c2131135d4c9a4c2e0200b0e4005a1a87ecf70b197ea565384c7e4c174d4e945aa882ad6190a043a1516c521c4c634bfe1003637368c518de27dc8c809338a4214c494be502b4cf4d064a445a7d0a10a0d130b9a44c394bc002030684262081499d7ca95bc9d76ab44c1c4baa66025e31db4a42f190f5208e00a5b1084bfe4b9551dc246639cc6762ac22da09841108914be54b7a1aad6464040217e5e1101a9b5a9dc80a4bc94b618361c11ad23a331d741a34e42d418c824bac4b4ba9b783947c91381804007868824e47274b8e4b3316aaa680989af379c945116b65440c064b724b1c87c3ac905158ea0b08144367aa8510f04b554b084fa8c8c26669ad0a3005172d809050c44b3c4aed033d2c86aa5410997c42131845a3cb644b1b4ad8feaa251ed6c6310b00454aa10129c6f04b014abe3484e012be924c7489781d6d014c83834ae84aa52951c6d323310641d22c382c0c82d9864ac94a8f93d924c4f5730bc82422c13a0a04b4174aab4a7b6b6712d11ce07c258090c92ca00f009a4a914a60d4003639889ec6160bef41c2702039694a774a4691dd4b401b64a2900e02a426e099546f4a5c4a2d572a1ded80e0a1422891c202751b589c4a454a0f6b4028076821385c943d975887c683a14a3149f086000406446fc2d078df7bb08b0035234a1749d83d109a2297d8a814c0ea215d080546e149fc49bfa220b83f24101fab58dd46c05ba4c00449df49a8618b05de5b4887c29650d8202426381d49c24991e342b2713a9d241a04b50988446259a549a54979cf22c033fc40e95100cc37c8013e062e4987496298974642f355a4932748a99500a84a64496c494c2ea29b839352a4305104406c60a949cc49504933d51da2900f64386928621c4fe093429449384917d0102ab5d66141822eaf550a090696694918490269f6d535a1c16a549408220a1e1885a348f848eea0542e7677a95b4a5989d0880816042548e148d2318208aac2500757c679b5443c07b08848c848b503126221d6ce2b24ece599d02831509b48ad489b8081f52150feb7045f6c02da2c00487a4898487e21598d0188b4108c1686629673494a7348814862188c90a997b0047067230f06204bf98a4863484c383c10dfc052ab6d87438d002fa05090484948346e5c500b16eb320080230fb0890445db482d481a956e6500998229e768908a7f2255c61048114801f9c0b83c43049c2b022d44c13cbb42c447f947e4547320021e2ead08a2885dfce111125747de47cc03d1bb2c82b70232c42640c17c08758c47c747ae422845907c0a1f0a9dc3b24b81f4e07047af479434080a04aa1da69789c6e56351e0186047984778011c0c0e400b7ce67e83c3e1a7708110478647540b08011081949a19f477bacd6e6161e44768473dda123dbc4e8621b224ec42031168d609
  | 12 => 0x5447542108039657a7674854771c29884890b3815429540bb64921a29ecd14f240b64a1d0120e309540f53f1d034c2741f1443322cca3d0320cbac8153f753d66a08ca12538a49c490f1146d2c25962953e053b9929109301732289a654af4cae84c954153c8539c8034f0c06c1b2a0d6fc20b3d122455b253ac5383948e26d3354a2a490b619108c8b4c5365391536a0d0465657ae4a62892d38a9281194895537a534e20114c0ad6524da25fae92e12029305c535d5338d32e2805c5e69ae02c1193d20211610d5344531de4b526901d4a4230184a512f82a1b4cb53295303ac88127aa81da2655176cd0417424d12530e52e9b30c2c84249f1f4848f1921b5b00c0a752ed52d7e203d564793d1bcb05d828928602a00452d252bdc4b4eaa0e0a00d3b2b41015d1e55728452bb529e052c928190689d2a5ac3653a6d96425552a05287a9418291e3b4f02a16846d6610490ec05289526b2f369002a2b808c850894ced55427136526c52521a5dae0ca9b19911e12211d3064662cc524d523c24b90d9adf63b288da464225008445715234522400b8a9702b4762262946560d94988451521d520670b010b012b11e0d8b4d6e47690ec0e2520451eb45b2700e4418969392498de0b327214c51ee51cfc013094c6c812d282ee0f291907e501651da51aec109a100f50488621ee6567b08b2371d51c25194b1850a47a10940b30e5ac5104ab4be4051ac5177508502a127c870162d2ad94ed0318de05196515b3418b11b0a310381ca670ec405c2f82c51775145b0835f2853c974734e7800958c0683885163512401f026020050cd65f40ed969bf8f20925149510c4a206eb5220f8a2531dc90485530158a513250efa02b95004a67031c17d060de9518acc3511650d54810ea919acc6f0da7e7016c603310b050f950bf166354702dd60957c188a28bd028702850da50ab2312ec87c9e564ae9c8d027010189a4050c050905582d4a44331c11e283d024bb4ca3ce050a750751d7a99d04ca44820e005260ea353b31c508a505c6e703ea5550085f8908f011a0acf7203506e5045a03e8b443a596a324dc0742285868145504f502feb2568f4442e4e2b10d0960a3a9191c05038501222827c32895d92005579818c76200ddd501c4ffa0044fa70f69d448bef23018c00623b304ffe4fe3dba31128b402ed3e044c64d3495c12414fe84fc73d10e39389648000824f086432891edf4fd24fa92c844ca1a32160a4133b834e44d29d5a4fb84f8e4059a455e1d0a0d5bb2613880e275a284f9e4f7580c4588750af85ca7a3b27108f0070214f824f5c5d34b201361d247580ca4d6e88c2c3824f6d4f3e08f0183e48b90240f309e2411506ddae4f524f23e4a35d1a1a1908cc0318a064e566b7134f3e4f05c614512402822c232941aad9ec6d13944f274ee8110213324174c21fceece0c1bc803d604f084ed3be912b3539b0063d004ac4c2424df8804eec4eba629193ea60aa6c1c0d2e4c05974091e24ed04ea3722a90da6373c0c805552b010c8439354eb94e8500881b9f8d2a2610fe7624205245d1ab4ea24e678448b5403657481119b64a1f8988a7e44e844e51cbd512d770a781283000ec2803185ec54e6a4e3604e930dc2b341a92f312c822d443254d4e4d4e212d86db48d66d5402c01120b508822aad4e314e065909743121307f1786e683cadc4a80684e194dea8158a786e01448473c87483013e9b6384e024dd0228c09a023d3b4604913164fd408498e4dea4db34f6826116020bbc0a01799c28fd7401d
  | 13 => 0x5aab5ab9088ed76a5419517675310884a1e28c085a945a9a13101e024ed21a51ec6fa0dda105e1a85a7b5a816a293013d088d3a884164fa4076720135a5f5a66b13c660e045c2dd14cc09971ba83c2265a405a517b558023169bd78300887e8c6124086c5a255a3874a24134c3653b418341b8ca341a849a5a0b5a1d06b220309ae4370fe945d9c9641848b059ef5a069b07c522ac4c4e51446832c011b2b10e59db59e739800ca16800a623865f415693e458dc59c659c9023d53007170401a39828ced868b9ce459aa59b0e11e23c06b93219c16601c1f8424da61598c5998ca24232555c656f914db548a8a29a102596c5986687aec2530c9add69100135a8d1240205950596ffad41a0918289bc50120e47666970422593b595185c8e068821aa20232131d166d6519d5592859316e06a80006c0190681b151fdf8396499590f59160c48f3c97cc0c808d0a70432012e373758f958f826d501e062c80a42990ace179921e4bc58d958e512334ba867dbdd0c658894439020207058bd58cc59448d9e064233ada63a3041e934c85058a458b112992d965c02c6c0ac665209036d213b588a5897f0748d4c929884510d82323329436ba4586f587ed998d640589e4c48022528bf272103a55855586606b081cc032c37cdf10b3c30d4538800583b584a21b271501249459fce4582adacb23a205824582dd0e246aaa10864420d0db0505cf69a1d5808581412daa455481cae74ad050ba2b340508b57ef57fa632d4f00604919ac0c9210a797b2e05257d657dfbe5034532c402a49410d8b8cc2b791a457b457cc788e2eb75ea7d0a1063151088140075a579f57adc486ea00120364703948157ba5dc8b83578a578f09041c206b869164d2f160df14384e8a576c577af45ad8ac880c2fc603202552357310095757575a6717820408c2281688e069f9b63553a9573e573f038b131955247243d864c4e0a8da843c5730571b090c054401280083a6d34ab3fa95a67c5717570006aacf09212a90f0591510e4d2d1650e56f456ee7f0390df29c3bb3c80782d00c43440c056dc56d1aca3401e09ee1410525c3f21d401a36b56c656b20818e10a079464a6f4c61e75a80b8b5156ad569ae065c8c60830cae10b181218778d150c5693568234ca04f25b410395c221f904243e3c0256785669a965c2144a60739a46921869b48b0c25565d564f4748b76938d0a50890a74090c52c5877564156379fc00415b2398ec5201eaba24944603a562356212c3adf4ec3402d861385008134bb8078560a5605b81718870927a2144740a758c2d059e955f255ea1897482106a222f3c268269ed84d550855d655d5c51eaf6400d88b4520a0500b9f0720a255bc55bb5981b4af288046c5a27c4250552b992255a055a1f0b828589e23a3450543d4a6615c1c1a55895584a122a271d8c070144655198c261f0bab5578556309688042008c4a31c68777b1fd50b142555c554ab891ab03e2d050c7074c44e4182daa38554155314f2648ad324859c830919702c5b384325530550eb02612c0422038104f49ad1fa4d5c3e9551c54ec06a011a85584c013f85f6c168a6a37e8550254d3116c4f7038540695cc12300f058be94254e954b78ae468b3609306033119844c1f24d9ec54cd549f8391f10ce5771248706a0cb00a08ac9754b45483854223cd58353a016ab45030a68a45be549a546a4ae40328a542d15d910bd4c350bc2422547a5457bb5b28e6704dd8620480c7118830261c5462543a75248021e3f2014c0a8b5f4e1409bcb2
  | 14 => 0x60936087000004163d66af51000009c84209108e6079606ea2a0e1392627652145470ac0d8d818966066605046804161600a213c804eb68a9d70de43604a60399b958a0168158eb9244a65d083e86042602d60246cb259a4e223e4d01304864b11d0112c600e600f706fa8c8265238fd0f101617c9a501005ff05ff6ccbb70a64be700e032040f199408f70b5fd85fdc944663648b82816169b8801b30586e945fbd5fc3506c1ca0659fc10ea191e25e1a201a615f995fb3f2d39dee3c5d829505202010c1023d485f7c5f9b69a52834a46f39348652d0c15a90428b5f5d5f864b2487b938e8a735944970428416580a5f4b5f65334aa4208800d8400c954b9672dd06bf5f345f4812aa49c8b6a040a86d058607415bbd525f195f2f80272510cbf0a3d97f5098c7240658205f025f15042e622b104931caea510d940fa4c4115ee95ef8d9b4453032d22122244aaa4e8d05ced55ecc5ee233e06a3460378e8d481514c91f8850225eb25ec7058965aab4301798b27218544b0f88475e945eb14a34a36de628513d81c3588008d726825e815e90c04814b14040ad141fa3e3489dbe52685e6a5e743109c30380a898978ad62c74335524685e4e5e5d701b066f60b078a60f84d980864b84505e365e411902310261a1c9fce66d8a5d0e5432015e1b5e289a29033a4ca2539364967c85134d24085e015e0ebd28506a288261e340d68f15974d04145dea5df28014e22254a2d1c652e91cd12b1d0c295dcc5ddb87507c6878742ec970aa8196810b91145db65dbe2210e088d4206ab98de71b510ade05065da05d9f9a0530280818395d45e2c7d371e6c6205d875d850ede80664050726ab1012e818bad0c955d735d67509080c3845a25a00d2f5f2c53a1484e5d565d4f655f360a41f348319a208155a600b3cc5d3a5d37b43633960786227248c94828d868d5095d205d1be8429a5c109f206315b82523af40ce945d035d0443bc3812712693e9a041c6e50e1948065ce75cecf010600eee0e375c05e99d30107188835cd15ccf61910b0c3a010d2a0e46f0b1c4fe52845cb55cb5d88e771954a03268076180e2a156cd135c955ca2ac4d8992ebf0f06503926061100c0e1a5c785c8d4d1dd585a298958a32200a6a152168545c655c6b15032b824e000324ea7c845da1d738d95c4c5c50e08353b00dc7d0081a7c0c0d922826f35c385c2f817200063603a0a35c8c5f79899c4f545c1f5c170871ac0c648f438ac18c42c31b3094255c065bfba4b0398e694d0680534bc4708032b95e5bea5be2a892d12ce8d2233647652851162d1c815bd25bc7120b47b321106274ccc4b040ccee99035bb45bb226846333ea2d4e5c995388c41080b0835b955b9f4892918d33f9fc8c362d4a42400201325b7a5b85524c8294c487e374ad231d4b2b6018815b5c5b6fc275728b172241fa34880d30c8c9b4015b455b51540ce80896070497a9f017752958e3605b295b3bb85c2a80331f0ce30220d45f4ca0c20c5b115b2100c0f1cc4b60a88d77320432b01f16505afa5b022f01a0f4560059a040f65a0988ff261f5ae35ae64a8504b284aac524952ae34949543a0b5ac85acf31c5679779901003860a80600229eafc
  | _ => 0
def rankWord (i : ℕ) := (rankWordBank (i/64) >>> (160*(i%64))) % 1461501637330902918203684832716283019655932542976
def biasCorrectionGroup : ℕ → ℕ × ℕ
  | 0 => (1179,0xaa02f899f56c8a95029a28b026d1814641c77e21806ec5efe6601c955d89a4655818094dbd5ec46653e23f691f038c90183280e5a2c80cb926e8b2e21bc9b81ce485e187471a14605f110a84e10d583e90a6030d07d824805a81a103d411502500a60128054006001d0000000000000024cc24cc4bd5c6297b548dc000000000000000000000000000000000000000000000001b6869359b6e27f811dc01676d5c74e7cfc5364ca031f0447108a3f14f33b9e8deb34f0cb1302cb842ba2a642754950a34284b1f687539bc6669186258f95324c5123a4088f7e35a8cfe2bc0ab422c88a21ac06cc13e05260e003ba095027c05a817802d00ba01000380000000000000050ca50b498e020931d42a3800000000000000000000000000000002150c05e7cf2f14dd3938686d1ad26d965b0ea5e62b5455dba9dc50ba9a1d28f235744008128f821d6038506a60cb597f42da455cca31130d242843287f48eaa1bbe32b85fb8ad6145a24a4445079d0e1e18b42d884e908f00f2c1b102d504de08140ce015d01ea035003c806b00540088000000000000000b324b29d34695c268f8ae7800000000000000000000000000000004f5ca90729327afc56f94b102e62bbbc2f8172df25e1433966f6ebe219b8aba65e9e9fad5aba4554f1a83991f69da740de6a4ce8d17ad33da53c0b77125d28363fd08bb8db61dfe2e6866009af15521fc445f06560e1013a02c203ab08520a7017f01c003fa0440098008b012c00b801980000000000000019171907a6ec3e34ddc184f00000000000000000000000000000000d223a24b154e1fab8df6e5ab315569a1013dce56349b68a7710d1ff33ee37586e721aeeb4d96256c0796512ba1509e9d65216a34c40887dc8e4c9bc732586134afd150725f647fc8160f361b2a32a05980a581202211438206770a8a13781e3037d051009480c20166018202d8022003a000000000000000390638fd4eae9ec9d64425e000000000000000118c91295076d01a2f6a4f122e654e128d688d1acc742c2b4b880b43caa4ca6469cac98c88f948bd483087f6c770a73866b8e683260925d76561453584c2849ce42da40ca3a28384e31fe306e2a6c2924236222781cf61c64173616d8120e11de0d740d92098e09d0064606ac03ae041a01ce0218009800b60000000000000000845283f29f4932d3e9f12c0000000000000000307cb032ed83ed3f2aa22a5fa7d667962520a4e1a27d62469ff2dfbf9d7cdd51db1d9afa58d618ba16a49693548894865287128e90a050ad0ed3cee18d1d4d31cb7f4b9bc9fa8a1ec88e08bcc73dc772860b463f04f28525c3f404280312c342c250027541ab41c101214129c0b240afc05a4058401f401d000000000000000013abd39e9431640a8640748457aa2a2504da81f83d105e698e42a718fb527da6c6c58e62162dbb16b08a8ce53af26ce9336e8e2b464aa067cfffe75a639f51a8c0d0d45f392ec395350a65a4b0124af906d4805c38fb1bca0c3545f28294c14140897842a81c090d8e859502b06113e08458334818580907043c017980ad4036a01848065002b40066002f800000000000000003054b04aa911a3b52258b51)
  | 1 => (987,0xf78ffce7befad89dffca1d0bbbfc20ae1b40a0ca6793e99a8788d57bb81770676165a6b35b560e5195714864dd3fb4523753d12f73592812ea2152821b621f1601c31141700d312409b0de06b0a304507102704601102600500d0000000000001596157948597f090c315980000000000000001198895c20201cf7277d39b9bded7067831e97f6b8a588aa9145e9c64aba3b511a81d3e71d60e2a6a033097d0b6855228892e48ea42c1f00e9c6aa32a16a0ae44b424f0f707b831819509a050c1d00f905482dc0ea07e025813c05602700b803401000000000000002d7e2d52916447522e793b400000000000000026633c88fe4a061a71437db4035d42ee36ca3715928cb05ce2ea1556aae4e226f51d28d440c1fd4ea472134a1968bc459d29c13b492a44c1ff8ed06e43291770aa84e6237100074432e17709d049c1d20e005282840d207001e011c0380250048034000000000000060246005243ee6a48ba2f680000000000000005626bd542ca42cb6665d1928f1414e146f227b737f9c82ce1692af45828acf586275d41c8e8490201107c72b3b31984d305a52e893e0a284592310f1077a3351938ac453a23b10f873c35c16e0a484741de0d105302400d805702100b004601100580000000000000cbc8cc024b9600497a5a0d0000000000000000d075f2b0c364fb62d37aa733779de486e4990cb875be19f28e5072534a1a1cc095ee2be55729f64d2a3f514c80c3d99ca4d966562f61650a424d923190b076638d1888bf05042730ff87dc316189093849c1a80d004702240a605201400a401a00d00000000000001b411b1049dc4b493c6e05a0000000000000001c85df66aef445901c32dd56d6d5b7a8b50ae7032ad8fe44f2112fd97933a11ba4d3b64830156b2ada51a27052368b64091ee8e2e6cc31697b8aa451824591487aa39a1980bd0532260108077432c16a09604141a60b204481b40a2036015004401c00000000000003a4a39ec949a279294e3eb60338439e307bd5c447395a656ba189963ed6da5c8552d55593904e7120347cd087416cf1f3b48dc63568c772fecb392abca0525e88e321607d11d286d0193c5e11594504122c4360f183760c602c909e822d07b41a305c412e04140c902bc07801a403c00d00130048000000000000007d2c7cc12b17daa565f47751631d1cc630a9c784f8b42cee763e42d6ab9e0c6835a4b6eb18ea7fada099aa9da8c026387f122b872d1f666729c385c11936519966047b13ac3e9111c3638ebc2e60c842730a7420a88941ab86de157855410d03fe0cb82da09201e4062811a03d8086021002a00c0000000000000010f610d425a41f44b4dc80e)
  | 2 => (859,0x6c992666288a5fe7f459c76453c6da4dd6584815db42a5633d74ef38947f33d4132f43aa2af34626c2e922c2921ef2411b41f617e1af14b16e11d1320f10fc0c80cb0a20a108007c06305b04b03d0340260200160120090070020000000000000f330f3b46174e48c44fe592270010feefefdae0aec0d1edb2c36cacb58baca86ab89b89d08f28f283282277875e6c06aa60c6005625604c04c642843839a3b23183302a62b024023e1e01d618a17413e1200f80d60ba09808606205c03803a01a01e00800a0000000000001fa01f888caab1d1981f9b225e6b601e445df21edbd9fa59d5d757e5b596019554317612755850d13b4f3d1fcdc1050c58eb8afcd3c9b8bd8888a8077093866880857c6e84a45dc3dc4e432c40429033c2042801901d812414c0cc0d807c08004004001801400000000000041a841a11a576ca3506a76578493d22444ccf3f8c7dbb042f36abe2b28399ae8353aa9b10a6e2cf2362919ffa561cca1c99c9e59701b114597f91e1508f99260d68fe8b50d90980b607d89606587984f85f83d04982c83601e02481381580c00a80680380200000000000008900888a36c73a46e3df6cb11a80a589da9a69388f889d8508077af7767136ec67d6665f15e356b5664ea4ee46f47c3fa41038b3a93223492bf2ed2642962102421c31f317e1a713d1631011250cb0ed09d0b907508c05106703704502302801101500600700000000000011e711c1471f09a8e52fb5965192b4d979d3676212034af0af346f671eae2d09ccfaf5ebd8e2aabed049b4be88b8ad47ca9d06e88da6127ee54c70e4986383f456c35a4b02ca40024c35a1dc2c217623a1181c60c815c0880fe0560ac03006a014038006014000000000000255c252c8ed088d1dc8a5332ef37af83056c3ad4a90aa626067823124ca042225d89f9daf5d25875acd61d8853e96511cd43cfd523cdfd054c3ce88ab0cc4940b1c7ec98c6b88145a46b44a457c3b446c2d83802142b01781f00f814c0940c804c06401c0200000000000004e6c4d9d1ed3f2a3df08067436f86d1682660e125f45a5d8b53d525cd8cc247946341c406bc4baf370b5bb1fb0c2d2abfa8b277a46a32a061f11c89b518d97b1589451271130f98e48d10bb0ab89688907486a85685083d03a82882701881700b80b8038040000000000000a450a32a4029b4480dc78c)
  | 3 => (795,0xa0f1925941c8bef5e07b94784d55bbb1865eb75762a355e9a53a2314747f9019ce39a688cd9782d85449f92b22e418788e419a318550ab1142483707b0ac1902104e0600f01102b02a0780581300802c00804000000000000bcd0bba446a4fe88f268576d23a55c84b421ec4b671f199a4c1b608f4d6038e500d2922309416b20eba8a34e938bd21329e768939a52045d46f14817a4744f8f310a334360aa0ac2282186d0641501183e02e0b00681d00a03c01005002000000000001856181a893474512a33eaef8cc6b231e69ac2d9b4f924139e85cd65ef315720b55a2a985fc9755d2254f47bd1e9bb40462ce595e32e4d0b310b26e398858c51c429c5f08a1381c43f05a0c4114258320720841501203a01c0880200c0040000000000032443181132ecea26cd685dbfb2558a9ad099b72da41465859055edbc671ede9a33325febb55daab4f69ad1f22e40a7d4e79bf338630b595c27c4b48b1031de364670b515a250478770e61782d0470860d0178230400540980b0120100180000000000067a0661227f5ff450bf6cbb2fa8a9ee359cb7324856787d419f6caa741145ab3fc620ea566359514c35262c44229fceca3e34a7f8ba9c228c6308d9581e64a0678fb15a344468ac0e022c2a86e07e14c1683b03a0a00901801602802003000000000000d530d3745334d88a7fe09784f60dadcab526f6ce9b0f2369243498cf723738c82cd01e02f76dcacd8fa715ac8c1489f449e6f1081883a6560cd1292cc3f09a8d320e2b86e88d16c1b84a0540e80f82b82d07a0781401302c02805003006000000000001b7c1b588ad2ec515d6e82f1978cb8fc62b0ea79fd8ea4fdd08875a5f650473128da44455fcfa15d38d4f0ce11cae73faa6ce2a5231e838af1ce2606448215a1b449c5a0f8122338398a60b22082186206011c100300260740500e0080140000000000038c8389d1685a8a2d6aab5fc2db9cff376c0c09922cddd4a6d5966a4f88ef24e0dc33782f59b637a63cc91692d3514a1123a3a40e7d0e61b53265f0ae9462544487e8e41a42e8558941121c8358550a20f41d02904c0600c00c01801002000000000000761074c22edb4645e6cbeb)
  | 4 => (795,0xd2b2ac52f6b82c5aba959f66693a388860c7d5e3729bc689965f1715694d4e52b46d0a3f8eb390cd330b02d8952807c22c661dc521904014c30114210e0140ac0c07c060540102c00010000000000000099909934315ba0864e44540000000000000001a6eb78c647725dd59575415132acb114c52ff3f8ea3a4d5b54c2308afac09da7a8ba3c7b2006b9c85e1905195c4612a3b8fc310d4280ae1f88e18070118560c83c08826058140280a01002000000000013a4139c86792350d379e280000000000000003d1bcf90b1751a63149b2d990ea186e6a7d635746016bdd1635a25b1765314d4b526441013d4e0368c2300a72a08d244771ec63198501503f110310d4230a4180740f04c0803004018010080000000000286027fd0d91bca1babfa54595db0595bbd5506e5528b59440c7cf8ae638cab4cea752f08fcaaa0d264774889af1e460c6b15a1764cc5190f1183b03c0ca0ce2a82c08d0941cc1e85d060124128380360a00981b01a0440380900600c0080000000000052f851ca1c6aba439dfecb808f99e1ba670ad9da532a620bc16b2ba53aa1933254466891011f63a6728d31a02f85e0aa15225e4b48690a1da39c670c81602b04a8920f61ec320650a21402003d0620b8120200320500780c01001801802000000000000aa20a7f43b7566878eeb56f0e31388830d35e8b1371cb6da72a761e9d968a4552c8592f1e94526fcfa9963865bcca14b2ce4a89e10a22a3ac780ce19c2c85809812a1fc3e8670cc1482904007e0c41702503c06809011014024028030040000000000015c0159a87c4ac90fc8502e0fc5e7af065ca3d46a8e458b3515b6c4d50ad84d4a791aa674088c4e9a0034c740bd9a22a05e4949522084ac7190518c384560bf12827c3f0810d41982b85008c0f01b02b04e0780e01202602405004008004000000000002cbc2c55103a13220ee9d5c26970f96323a6828da1e432b700bc19dab75f2a0d5ba504f28811e9f040c70ce91983425bcb914828e4908f1001f23746c0bd17227c4e0851041b83485a0a41281e83a0580ac0e81d0260440600900c00c010000000000005ba05b6221de3d444ae20b)
  | 5 => (731,0x9ce419361c89df8809d5775b46e994665755e1575613b4e52147107404ee3a0d6340bf2e0aa28098228871d8771906714c591144b0e03e0b43208c280681e0481602c100140b00806004020000000000082d080741fac70841d8954fb5b4e8564d5518c3cccb3482a3c3a953f487bae7a36c6db2a61aea56aae4ca72432383aa00329ca2b196251641f9321a106150de108b80d0960a0760705a050400382a028180180c00804000000000010aa10628437aed08bca12a619623c8be17821f378dd16fdb1671915e973565554e9394711d40504398ed330d82ccc3270b02149d1c08a1787813866100560cc4809c3a0742c05821040180281001c090100400801004000000000021f4216d08f5ea212822054c56ac79534313c3eb263a711362fdb1eeb2e0d8aa2c7a66b7230a71fa981c68a1967c16a6e14061918560f44b0d2410b2370942e07c258661d856160460f8360b026080160500e0200600800000000004528447212fdeb42721b6aad295a226b976428d61983df17a5cc715a868d8660566581474fd294850c418f03b4d4354bb2f4a429c8e24c79200651bc531804114432108270d01d0a0150740e050080340401c0100c00000000000008d408bb4282b1485295e5530db31d55509cfaf74a2e5c4ad4bf6c53a2b6354a83089b2be8e27882a32771f26b9b660980559504b922418fa380d42e8b6260981f07c188621304c0e03809826068160400a0200400802000000000011fa11de854ca890ae0272a90d1264c4239b7a10ab5e89fdc29499c8a17780155765346d115644f75bcdb534c14b4a9438933c07e3506a2ec5828c482343b1e02f190251481b108130cc0d090080600403c0201c01008000000000024b0249d0b2ab2216e1b45643685e14fd8337d2b204d709484f2c36dd3eac8ba2b535ca2b16922d082a9073a546521c579e84b1b63f1883415c2993020906188de120b80d09209870060520383602820018100080600000000000004b084ada177e304301422a)
  | 6 => (731,0x855647d14b751336d51d65d085e8f3578df510cb4acb844ca53f09439485340762ec682a05b2584f210441cc3a18c3115428120200ec1a0bc15094100700c05009034070200501003004010000000000070a06fa4108030823f77d40000000000000001c7bc6b2b991a15de535f8851df12f70c6199015c3ad4ad749b1104b239280c88f2b9f8986e211787251181105039108b838250b870261407838160a03818060300804000000000000e500e2e8248cd104ef95240000000000000003b5eaddf333baec1642cf74a6d66693e8dc96090d77bd5b6de643216ab452281288c421ece86b32174ac4f251087e361a8ac58211206438120a0381a0a0381c0604008040000000001d241ce105052d20ac420480000000000000007eb93dad5eeb1f9aba5eeb55da0d06532688c31f6f473375a2c85ead154a24c2450c813b1c4d0632d1549a47210ec6e2f170944c1c0f850300e0882418060380c06010080000000003b603aba0af5be4175a329a195397d3a8e52384d0d7c0f7738e26b4ce630bd5b0ac5349d4bc8e44c7f3e072374663105b2b4512604720c3e1bc361782e138260fc1f0c81909c130740e0500b0340801c050100200801000000000007960770417cb9e83266b540000000000000001dff270389a3d261f0d6bb55469d3999c863509813c9d6dd6ab297eb8552992c9442a08ea7033980b4502690882361b0ac58211186038110b02c2007058100c0101800020000000000f6e0f268336ac106c50426c3616985a66d53e454d61e471f8415d43b9b1365903156f2c95127d35231191ecff1ace716cd0130ba0f8a40cc8e0a87a0886606c540544403c360282901c1e010150080d004070000200000000000001f901ecd06ea20a0e7ec5531f67ae352aa93e2732a23d17209049d8f21ace0184ce15cbd936ae1149e8f68f8da818c0738aa660945a0804e86e43060380522e8462583c1d032158280f01e0a0140680a0400402002008000000000040283efa0ed33341eef56a)
  | 7 => (667,0x82e45e17b6e595954f5c4e54f244c43d14fa3eb98e0d332304b2af27a788c8d1e9f46a6e169804c531011c343c0a0c81e29060801418040440c0b0201c0603010040200000000000063706204034f82809c595369b7d4ab13ba149659108bbee08e878b55bec366ac578a0562413a80479c9026639968cc4f2d1109e39230b87c251b0705e1414038420a0d020260606810100202004020000000000ca00c72809c101019b7f263bb784681e98970dc99f5b5f5115d2d4fc5d2102413b4ecd83630cc4af2ca70a289249e084681d964684c169004c350f8ac32220986c1a15040400a0b0181c0403008040000000001994194d019dd7203ff8e4c6bad06dcbd338e3c034accc2a6aca6aa38f25212867a9e1c46a681757e50579153e3b478c5022939888ca1b2c05496111f038640c13828380809818180403808080100800000000033c833920409a040997b69cbddef960b1d2699329ac72410685bc1ecdc713259eb75e29952974ba250c7c3b1c0ce642c964964f1f914683b158c448270f0783017098401c0b0501c0c050180c02010000000000695068b409b51a8166eb5301fe3bbbadcdfb2b46b9c3aa2d899a8a2e6e7e8f1ca0a6776971ae52611215e3e4e8d11a2c3e890de1d3085ca812240347a091901450020f8002e0007800120002000020000000000d560d54816bb5d03376926f3e4aff228dac97e42357483565e93e71c8da70961bc568da5331130b045270fa89381e0c6682b964964d201086a38150c042280c884241a060500e0f020280405008040000000001b201b19034321a0745924fdab9d8a26ee5b9f8be12036a76545b13962c85670b50bd920e24033ce2bc31aa4ae9725a1c7e771a1a0565b1113c3443098e01a2d0508c101a03048080c0101c02030000000000003738370207610e410403a9)
  | 8 => (731,0xa531270b5932a22a9b8223de683711e1a46e61191665b521492c4a44108f63a378ccc82c2d094a21e240607e121b0345c09130183c040b00c2002058040e00020000200000000000059105713f7913e7f2a4b5200000000000000011f9142e22f880b95e2d370b09a4b261a91689653225307c459c0fe653996cd0512e91ca63e248d87e2f1b0a45a23128783a190b050200f0602c100802814060300804000000000000b500b047f1f1acfeac1d2400000000000000014d914d5e51d6241d2cf13636c84c70c2d3e0a2e424b4484be1dab4689d16a3c4c81101cc36650b960264d0790c1839048c00e27030780a1702044060b0101802030000400000000016d41670fe992c9fe0a10480000000000000004d65d238cc4a0b01793c1c2df68b3982be58ab9469f4b24512843e1e0de6c32180b45428924903f1f8d86c2e1709c4e211006c34150a0401e0b0581c10040280806010080000000002e402d91fdea113fd7e1a900000000000000009bcca4f1c8bc1e0ef37bb81cece6baf58ead5ba79508f4da011c734099cea5c34944ba47298f49433208ac7024178784e190f8503010090301a08048140a0301008000100000000005da05c93fd48107fddb952000000000000000106cdbdf02e8b436aa0cd9c30242b385a99ec9a70a3d9a845c9e94c704a999085c3a948ce482d1009a38208c46c2a1688c481d0e0602a130783c140b0301c060400808000000000000bd40bca7fd80c90018e7a6082c5e8295ca265ad2399020d741e1591b93f1912716910144f9124e3104ce0e8ba0cca70b4950a08308c7207c6306c5405c4704c3a0402e034240281b020140180e0100900805004020000000000000182817cd000fa5200ef7150000000000000000462df04ad3c68adf9833a36be832c1e2a26ea5194875c1ed4c704a199065c3a148ce492d1009a37210b870261787c4e190f8502e1008030160903818060300804000000000000000030f8304a00e1fd4035e189)
  | 9 => (667,0xe1dbd3cdc5c0b8b3aca6a09a958e8a837f78746e69655f5c55544c4c43443b3c33352b2f24291e24191f151a11150d100a0b0708040602040102000100000000050704f03ecfcd07dde30d14a49cd5152140c38f0fd37bb0ccdc2eb30aabd26abc8ca11fa507087189e8546e121883e570d1342a43088e41c300589c121e040580e100302c0a0702010060101000020000000000a3a09f47dc82a0fc0bb3a5452c4c4611f05433c8fae03a33cd6bf322bcbaa02b248a084251dc886b1f1807056199305c43148ec48330f8ac36240b8742816088401c0b0581c10040280806000080000000000014a01438fbe27e1f8b7e74b4212c27c2d1d0a66ca65948d5e2055e76511ad2a6144160f65037124c2422b0ec9834210b87029178904e1f1006c32170a04c1e0f0582c100803014080301008020100000000000029b82901f86afe3f2b598984411eef473395aad76232966be51ac92aa644268f68f37214c27c2a9cc946a2018470581893c5446120f43e340d0b02c250907c1c19050500c10018300208000140002000000000054905323f2260a7e7ffdd33f5d4b9591e4f43924fe433b8f4de38338ccbe2eabcaaa0272488e85201e0746b1a17c5c541412844410e0e42e31098a41e220606c12140383c0a0a02018060301004020000000000ab40a827e6f3d4fd53a725e50a713e9a6ea6236d6ccc542f936b04728d06963c224da7c311c0ae65271688c4f1f1146c3c178cc522a1188c3a1d0c05c2612078341809048180c040200c04020000400000000015ac1548fd34a91fb50744d1189325ac854d114bc0512f13e388e0d332b10b6b529298929820a28747c1a1bc5c6314160444e0e1102e3b098cc1e2b0608c141b040540c100203004080081400020000000000002bf82b11fb17db3f7f7c09)
  | 10 => (667,0xe89fd996ca8dbc84af7ba27296698b608057754f6b47614058394f33472d40273922321d2c182713220f1d0c1809140610040c03080205010300010000000000049804803e35ee07cb0b4500000000000000001a96391497b2f65154efd38e724d110bcfcaaea98d888c67ab46ca26090567e4c6c445c3c4e34422c38242e1c24161c10140c0e080a0406020400020000000000094a091c7c90cc0f9a9e9223a72861adf86476179ba5867149804c5911948404b8e916343f8b8e62934090ba2029870921820050701018034520a1181c3a050b81024030680812010300006000080000000000012dc1258f96c709f3e619480000000000000003bf0b66ab0e4abdea758a3529fcc9c469940963b133610b10e2c8c280aa3891f881b871806150512040f030c820a810900878006000480030001800080000000026102519f3709f3e8f3188314c0b51e29c3098fb22ba87cda1c32866ba17aa8569b13a3446800f9d036680b9742653081241a3f050dc102f030a008210186804140083c000b0001c000400008000100000000004cc04b63e813687d43c2520000000000000001a5658d4b75335f1b490532f11cdd06caf0b8daa6c694b2849e768e687e5a6e4e60425238462e3a262e20241a1c14140e0e0a0a0606040402020000000000000009b409887d29054fad36520000000000000000382d3469f0e6ed6429e1a69f239ca09a1dd79b5519129710550e530c910b0f098d480b86c9c5c80506c44583844303028202014180c100408000400000000000013a81348faa0329f640494000000000000000070e6eadee556dfcf5a48d4c2cfbccab6c5b140ac3ba73722331d2f18ab14a710a30d1f0a1b07970613050f840c83098207010500030001800080000000000000027c02711f5de773edb7588)
  | 11 => (665,0x1e6cdc6a1aa758e49761d61f14dc5399d2575114cfd28e904d4e4c0c8acac9c908c787c646c545c4450344428381c2c142010140c0c080804040000000000000010cc10a4f6a6021ee6ee040000000000000000ef68db52c93cb728a714970088ec7ada6ec864b65aa6509646863e763668305a2c4c283e243220281c20181a141410100c0c0a08080406020400020000000000087c08687b74d0cf77a50a00000000000000009fc296b58da9849d7c9174856c7a656f5e65585b52524c49464040383a31342b2e262921241c1f181b141711130e0f0b0b090807050503030102000100000000044804413dcb7367bdefc90000000000000000682de0aad9a7d324cd21c79ec21c3c9a379832962e1429922510a10f1d0d998c160a930910878e860c848a830882070105808400028001800080000000000000022b82239eee59c3e008e2800000000000000029a566a2e3e0615ddf1b5cd91ad6d8d4d6d314d152cf90ce0f0c8d4b4bca0a4908c8078706860585048403c30302428182010180810040c000800040000000000118c1148f7b8a51f08e124000000000000000167094ef738e522d50ec4fab6e6aad29ebe92ac869c7a8e6e806274566a4a623e5a34522a4a2042163a0e32082a0422021a0012000c000600020000000000000008e208b67bffaa8f88c72a2bc7ca10f24c0084f21e3906cd618b2058ba13ab0449f0f24834860b1e8246f07194145b039440a47020f40634010b002250007c00190004c000e0002800060000c00010000000000479046c3e11ad67c694d920000000000000006b496543df3e59395334cd30c72d4129bb26b5a3b0a0ab9da69b21989d1619139591128e8f8c8d0a8b08890687050583840283018201018081000080000000000243823b9f11d683e466f28)
  | 12 => (603,0x5eaf59a254964f8b4a804576406c3b63365a31522c4b2744223e1e381a32162d132810240d200a1c081806140411020e010b000800050003000100000000000003e203dd3d27e247a9c2111769b608f4a85347b20710e66fc5eea56da4eca46ba3eac369e2e90288222761c6a185e145210460e3c0c320a2a0824061e04180212000c00060002000000000007dc07c67a6f02cf57648a2596a2d560541dd2db51d8d0d68fd44ed24dd08ccecbcd0acb89ca48c907c7c706c645c584c4c3c402c38203014280c20081804140010000c00080004000000000fe40fa4f51d451eb6951459b9d3b5ce31c8ae43aabea739a43521311e2d1b29182515a1931e109a8e978c948b11898e888c078a0688058604848383030182808200018001000080000000020281f91eaba6b3d7ce2c8708f6887607f587851714a6a44633f5c3a55354e30472b41263b21351c2f18291424101f0d1a0a160812070e060a050704050303020101000000000000000000040d03fb3d677267b1977d12913150100eeeedcdecaceb8c0a6b294a4849676886a7a5e6c545e4c5244483c3e34342c2a2622201a1a14140e100a0c060a02080006000400020000000000000830080a7aef7d4f672f621e2bdc291a265823d66154ded35c51da1057ced5cd540bd24a50890ec7cd46cbc5ca4508c447838643050283c202c18201018081004080004000000000000000010801048f620ba9ed6771442d43e4eba493643b23eaeb9ab352830a52c22281f241c20999d171a149712148f920d8f8b8d898b8809868785060404830302818200818001000080000000000215020f1ecc6263dbd4fc8)
  | 13 => (603,0xe3e74f2c3aed64a7766578d4604b7715b3f64e57b358b54a74c8519b4058e913434b8a281c8851c0c58212043800a001800400080000000003a403903caf57879af340e0000000000000001e7872d1b3066b1828da97522ce7f21d426af583856cd32f42ace282e949221c7c59c1064316084c110023400a001c004000800100000000007580730797bef0f397ac1c0000000000000003b75ddb73e5c176cd6a5425ca8b11fbe72e19b35ab9429489101f386cc1828548921c3c58d122c3890a1c1860214004000c002000400000000ed00e84f332df1e7a2fa3ceb7ca33c5b0412d3caa3827342430212c9e291ba59922969f941c921990968f140d920c100a8e090c078a06088487038582840202818181010080800000000001de81d51e6dcb83d02f8685da2569950904a87447e3e76386e33662e5f29582551214b1d451940153b11360e310b2c08270622041d031802140110000d000a00070005000300010000000003c403b33cea9a87a235e10d516c506b6f6a8e69ad88cca7ebc72ae68a05e9254844a78406c386032542c48283c243220281c20181a141410100c0c080806040402020000000000000000000798077879f3788f482322245ca25a60585e965cd45b125950978ed5cd544bd2ca51490fc80e870d460c050ac449838842c70245c1c4c143c102c0c200818041000080004000000000000000f540f14f423f49e97c894265fa2da9fd59cd119cc96c8144391bf0fba8db68bb28a2e88aa87268622851f041c0319029602130190010d808b80098007800580038002000100008000000001ee81e79e8c3353d3eb408)
  | 14 => (603,0xf737a48db0f33ebeeac36a2ca52f86b1ea96e999235a8149d4a690973a50c922a4088e1a3050a10203060a10202060410002000000000000036e034e3c3e5d078d34b4eb51aa70c9afe8ef082e278d46ec666b85eaa569c4e8e46823e76366c2e64265c20541a4c1644123c0e340a2c0824061c04160210000c0008000400020000000006ec06aa789851cf1db9ca04b2c42fc3acc32a02a7422481a2011f80dd009a805840160013c011800f800dc00c000a80090007c0068005400400030002400180010000800040000000000000de40d84f168291e42282400000000000000007abdcec6ca59a6608d6a0547539ac8610963c50d923140b0e283090a2022707981a54592123c38c0a281880218004000800100000000000001c081b39e33ff13c91dfc74f9e4a95458c41833d7a3971356831602d592952264b2344213d1f361d2f1b291923171e1519131511110f0d0d0a0b0709050703050203010200010000000000038603713c760ba793f1dd0000000000000000183c5ae15344ec322d42a6f66388acdfae72a99a75a913a14478e9b3260b15264888f1e30689161c4860e14284060c0820004000000000000071a06f27908658f2b58b9c00000000000000036f8cdc2fe9b18a8db95561cf7b25bc462fd63a4ed51b03eb0da83090aa0247479a185c514104430e082c109021c005000c001000000000000e540e04f249e11e5dab73c3303fad3c2a38a7352431a12e1e2a9ba7992496a2141f919d0f9a8e180c958b130990880e868c850b038982080106808500038002000100008000000000000001ce01c41e506b53cc96a28)
  | 15 => (603,0x962216875319305c514f84b810c83ad0ca02a4088019c0460095004800f0030009001800400080010000000035003373c086e0786afa0e000000000000000163751d32b244befad38aaca82d96a23248281e1c6e619155a4940f483100a3820c0728188051a1050310083010a00200060010002000000006ae067a782b7c4f1098a1c0000000000000002b619f724578549e4d6f219435cf95b950d12b044b0fa83890ca02c70999205869414484100c3820c042808800180040008001000000000000d7c0d08f08cb99e27aee3c1243da0ba1db69b3318b0162d13aa11a70fa40e210c9e0b9b0a988996089407920690058e048c038a028802068185010400830002000100008000000000000001b301a49e185aa3c5c77e8)
  | _ => (1,0)
def biasCorrection (i : ℕ) :=
  let (w,v) := biasCorrectionGroup (i/8)
  (v >>> (w*(i%8))) % (1 <<< w)

/-- Interpolate both inverse-weight partial sums within a quotient page, restoring its exact discrepancy. -/
def biasValue (i : ℕ) :=
  let page := biasCorrection (i/32)
  let k := i%32
  let width := page % 32
  let corrections := page >>> (91+2*width*k)
  let radix := 1 <<< width
  let p := ((page >>> 5) % 134217728) + corrections%radix - k*((page >>> 59)%65536)
  let n := ((page >>> 32)%134217728) + ((corrections >>> width)%radix) - k*((page >>> 75)%65536)
  p + (n <<< 27)

def population (x : ℕ) :=
  let a := x - ((x >>> 1) &&& 0x5555555555555555)
  let b := (a &&& 0x3333333333333333) + ((a >>> 2) &&& 0x3333333333333333)
  let c := (b + (b >>> 4)) &&& 0x0f0f0f0f0f0f0f0f
  ((c * 0x0101010101010101) >>> 56) % 256

def scale : ℕ := 16777216

/-- Positive and negative partial sums of the integer-rounded odd inverse weights. -/
def counts (k : ℕ) : ℕ × ℕ :=
  let t := (k+1)/2
  if k < 4096 then
    let v := smallValue t
    (v % 2^27, v >>> 27)
  else
    let q := scale/k
    let v := biasValue (q-136)
    let row := rankWord (t/64)
    let mask := (1 <<< (t%64))-1
    let p := ((row >>> 128) % 65536) + population (row &&& mask)
    let n := (row >>> 144) + population ((row >>> 64) &&& mask)
    (v % 2^27 + q*p, (v >>> 27) + q*n)

def progression (k : ℕ) : Bool :=
  let old := counts k
  let new := counts (k+1)
  let v := scale/(k+1)
  let coeff := (row (k+1)).1
  decide (new = (old.1 + (if 0<coeff then v else 0),old.2 + (if coeff<0 then v else 0)))

def block : ℕ → ℕ → Bool
  | 0,_ => true
  | n+1,k => progression k && block n (k+1)

end OddMobius.Weighted.Sieve

namespace OddMobius.Weighted.Sieve
open Finset ArithmeticFunction
noncomputable section

def selected (pos : Bool) (k : ℕ) : Bool :=
  if pos then decide (0 < (row k).1) else decide ((row k).1 < 0)
def weight (pos : Bool) (k : ℕ) : ℝ :=
  if selected pos k then (k:ℝ)⁻¹ else 0
def rank (pos : Bool) (k : ℕ) := if pos then (counts k).1 else (counts k).2

theorem split_weight (k : ℕ) (hk : 0<k) : inverseWeight k = weight true k - weight false k := by
  have hh := (arithRow_spec (k+1) k (Nat.lt_succ_self _)).1
  change ((row k).1:ℝ) = (if Odd k then (ArithmeticFunction.moebius k:ℝ)/(k.totient:ℝ) else 0) at hh
  have ht : 0<(k.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hk
  have hm := abs_le.mp (ArithmeticFunction.abs_moebius_le_one (n:=k))
  have hs : ArithmeticFunction.moebius k = -1 ∨ ArithmeticFunction.moebius k = 0 ∨ ArithmeticFunction.moebius k = 1 := by omega
  by_cases ho : Odd k
  · rw [if_pos ho] at hh
    rcases hs with h|h|h
    · rw [h] at hh
      have hr : (row k).1 < 0 := by exact_mod_cast (show ((row k).1:ℝ)<0 by rw [hh]; push_cast; exact div_neg_of_neg_of_pos (by norm_num) ht)
      simp [weight,selected,inverseWeight,oddInv,ho,h,hr,not_lt_of_ge hr.le]
    · rw [h] at hh
      have hr : (row k).1 = 0 := by exact_mod_cast (show ((row k).1:ℝ)=0 by simp [hh])
      simp [weight,selected,inverseWeight,oddInv,ho,h,hr]
    · rw [h] at hh
      have hr : 0 < (row k).1 := by exact_mod_cast (show 0<((row k).1:ℝ) by rw [hh]; push_cast; positivity)
      simp [weight,selected,inverseWeight,oddInv,ho,h,hr,not_lt_of_ge hr.le]
  · have hr : (row k).1=0 := by exact_mod_cast (show ((row k).1:ℝ)=0 by simpa [ho] using hh)
    simp [weight,selected,inverseWeight,oddInv,ho,hr]

theorem floor_step (k : ℕ) (hk : 0<k) :
    ((scale/k:ℕ):ℝ) ≤ (k:ℝ)⁻¹*scale ∧ (k:ℝ)⁻¹*scale ≤ ((scale/k:ℕ):ℝ)+1 := by
  have h1 : scale/k*k ≤ scale := Nat.div_mul_le_self _ _
  have h2 : scale≤(scale/k+1)*k := ((Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)).le
  have hkr : 0<(k:ℝ) := by exact_mod_cast hk
  have h1' : ((scale/k:ℕ):ℝ)*k ≤ scale := by exact_mod_cast h1
  have h2' : (scale:ℝ)≤(((scale/k:ℕ):ℝ)+1)*k := by exact_mod_cast h2
  rw [mul_comm (k:ℝ)⁻¹,← div_eq_mul_inv]
  exact ⟨(le_div_iff₀ hkr).mpr h1',(div_le_iff₀ hkr).mpr h2'⟩

theorem weight_step (pos : Bool) (k : ℕ) (hc : progression k = true) :
    ((rank pos (k+1):ℝ) - rank pos k) ≤ weight pos (k+1)*scale ∧
    weight pos (k+1)*scale ≤ (rank pos (k+1):ℝ) - rank pos k + 1 := by
  have hh := of_decide_eq_true hc
  have he : rank pos (k+1) = rank pos k + (if selected pos (k+1) then scale/(k+1) else 0) := by
    cases pos <;> simpa [rank,selected] using (by first | exact congrArg Prod.snd hh | exact congrArg Prod.fst hh)
  rw [he,Nat.cast_add,add_sub_cancel_left]
  by_cases sel : selected pos (k+1) = true
  · simpa [weight,sel] using floor_step (k+1) (Nat.zero_lt_succ k)
  · simp [weight,sel]

theorem mass_bounds (pos : Bool) {lo hi : ℕ} (h : lo≤hi)
    (ok : ∀ k, lo≤k → k<hi → progression k = true) :
    (rank pos hi:ℝ)-rank pos lo ≤ (∑ k ∈ Ioc lo hi, weight pos k)*scale ∧
    (∑ k ∈ Ioc lo hi, weight pos k)*scale ≤ (rank pos hi:ℝ)-rank pos lo + ((hi:ℝ)-lo) := by
  induction hi,h using Nat.le_induction with
  | base => simp
  | succ hi hle ih =>
    have prev := ih (fun k h0 hk => ok k h0 (by omega))
    have step := weight_step pos hi (ok hi hle (by omega))
    rw [sum_Ioc_succ_top hle,add_mul]
    push_cast
    constructor <;> linarith [prev.1,prev.2,step.1,step.2]

end
end OddMobius.Weighted.Sieve

namespace OddMobius.Weighted.Sieve
open Finset
noncomputable section

theorem nonneg (s : Bool) (k : ℕ) : 0 ≤ weight s k := by
  unfold weight
  split <;> positivity

def actual (s : Bool) (l u : ℕ) := (∑ k ∈ Ioc l u, weight s k)*(scale:ℝ)
theorem actual_nonneg (s : Bool) (l u : ℕ) : 0 ≤ actual s l u := by
  exact mul_nonneg (sum_nonneg (fun i _ => nonneg s i)) (Nat.cast_nonneg _)

theorem actual_mono {a b c d : ℕ} (lo : c≤a) (hi : b≤d) (s : Bool) :
    actual s a b ≤ actual s c d := by
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => nonneg s i)
  exact fun k hk => mem_Ioc.mpr ⟨lo.trans_lt (mem_Ioc.mp hk).1,(mem_Ioc.mp hk).2.trans hi⟩

def upperMass (s : Bool) (l u : ℕ) : ℤ :=
  (rank s u:ℤ) - (rank s l:ℤ) + ((u:ℤ) - l)
def lowerMass (s : Bool) (l u : ℕ) : ℤ :=
  if l≤u then (rank s u:ℤ)-(rank s l:ℤ) else 0
def charge (v : ℤ) (s : Bool) (a b c d : ℕ) : ℤ :=
  v * (if 0≤v then upperMass s a d else lowerMass s c b)

/-- For l ≤ x ≤ u, floor-division gives nested inner and outer ranges of inverse weights. -/
theorem charge_bound (v : ℤ) (s : Bool) {a b c d left right : ℕ}
    (al : a≤left) (cr : left≤c) (bl : b≤right) (dr : right≤d) (lr : left≤right)
    (ok : ∀ i : ℕ, a ≤ i → i < d → progression i = true) :
    (v:ℝ)*actual s left right ≤ (charge v s a b c d:ℝ) := by
  unfold charge
  by_cases h : 0≤v
  · simp only [if_pos h,Int.cast_mul,upperMass,Int.cast_add,Int.cast_sub,Int.cast_natCast]
    apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast h)
    have hh := (mass_bounds s (al.trans (lr.trans dr)) ok).2
    exact (actual_mono al dr s).trans hh
  · simp only [if_neg h,Int.cast_mul,lowerMass]
    apply mul_le_mul_of_nonpos_left _ (by exact_mod_cast (le_of_not_ge h))
    split_ifs with cb
    · push_cast
      have hh := (mass_bounds s cb (fun i hi hi' => ok i (al.trans (cr.trans hi)) (hi'.trans_le (bl.trans dr)))).1
      exact hh.trans (actual_mono cr bl s)
    · simpa using actual_nonneg s left right

def cut (x y : ℕ) := max 31 (x/y)
def cost (l u a b : ℕ) (lo hi : ℤ) : ℤ :=
  charge hi true (cut l (b+1)) (cut l a) (cut u (b+1)) (cut u a) +
  charge (-lo) false (cut l (b+1)) (cut l a) (cut u (b+1)) (cut u a)

theorem in_piece {x a b k : ℕ} (ha : 0<a) (hk : k ∈ Ioc (cut x (b+1)) (cut x a)) :
    31<k ∧ a≤x/k ∧ x/k≤b := by
  have ⟨hl,hu⟩ := mem_Ioc.mp hk
  have h0 : 31<k := (le_max_left _ _).trans_lt hl
  have hpos : 0<k := by omega
  have lk : x/(b+1)<k := (le_max_right _ _).trans_lt hl
  have uk : k≤x/a := by unfold cut at hu;omega
  have ql : a≤x/k := (Nat.le_div_iff_mul_le hpos).mpr (by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le ha).mp uk)
  have qu : x/k < b+1 := (Nat.div_lt_iff_lt_mul hpos).mpr (by simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul (Nat.zero_lt_succ b)).mp lk)
  exact ⟨h0,ql,by omega⟩

theorem piece_cost (R : ℕ → ℝ) {S l u a b x : ℕ} {lo hi : ℤ} (ha : 0<a) (hab : a≤b+1)
    (lx : l≤x) (xu : x≤u) (hf : ∀ z, a≤z → z≤b → (lo:ℝ)≤R z*S ∧ R z*S≤hi)
    (ok : ∀ i, i < cut u a → progression i = true) :
    (∑ k ∈ Ioc (cut x (b+1)) (cut x a), inverseWeight k * R (x/k)) * S * scale ≤
    (cost l u a b lo hi:ℝ) := by
  have mono (v : ℕ) {y z : ℕ} (h : y≤z) : cut y v≤cut z v := max_le_max_left _ (Nat.div_le_div_right h)
  have lr : cut x (b+1)≤cut x a := max_le_max_left _ (Nat.div_le_div_left hab ha)
  let c := Ioc (cut x (b+1)) (cut x a)
  have bound : (∑ k ∈ c, inverseWeight k * R (x/k))*S ≤
      (hi:ℝ)*(∑ k ∈ c,weight true k) + (-(lo:ℝ))*(∑ k ∈ c,weight false k) := by
    rw [sum_mul,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro k hk
    have ⟨hp,hl,hu⟩ := in_piece ha hk
    have h := hf (x/k) hl hu
    rw [split_weight k (by omega)]
    nlinarith only [mul_nonneg (nonneg true k) (sub_nonneg.mpr h.2),
      mul_nonneg (nonneg false k) (sub_nonneg.mpr h.1)]
  have bu := mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg (α:=ℝ) scale)
  rw [add_mul] at bu
  rw [mul_assoc (hi:ℝ),mul_assoc (-(lo:ℝ))] at bu
  have cert (v : ℤ) (s : Bool) := charge_bound v s (mono _ lx) (mono _ xu) (mono _ lx) (mono _ xu) lr (fun i _ h => ok i h)
  unfold cost
  rw [Int.cast_add]
  apply bu.trans
  have bb := cert (-lo) false
  rw [Int.cast_neg] at bb
  exact add_le_add (cert hi true) bb

end
end OddMobius.Weighted.Sieve

namespace OddMobius.Weighted.Grid
open Finset Packed Sieve

def indexOf (n : ℕ) :=
  if n<524288 then (n-8192)/1024 else
  let j := Nat.log2 (n/524288)
  504+8*j+(n/(65536*2^j)-8)

def value (s : Bool) (i : ℕ) : ℤ := if s then (bounds i).2 else -(bounds i).1
def sweep (s : Bool) : ℕ → ℕ → ℤ → ℤ
  | 0,_,v => v
  | n+1,a,v => sweep s n (a+1) (max v (value s a))

theorem sweep_base (s : Bool) (n a : ℕ) (v : ℤ) : v ≤ sweep s n a v := by
  induction n generalizing a v with
  | zero => exact le_rfl
  | succ n ih => exact (le_max_left _ _).trans (ih _ _)

theorem sweep_at (s : Bool) {i a n : ℕ} (v : ℤ) (l : a ≤ i) (u : i<a+n) :
    value s i ≤ sweep s n a v := by
  induction n generalizing a v with
  | zero => omega
  | succ n ih =>
    rcases l.eq_or_lt with e|lt
    · subst i; exact (le_max_right _ _).trans (sweep_base s n (a+1) _)
    · exact ih _ (by omega) (by omega)

theorem find_cell (z a b : ℕ) (ab : a≤b) (l : start a≤z) (u : z<start b) :
    ∃ i, a ≤ i ∧ i<b ∧ start i ≤ z ∧ z<start (i+1) := by
  induction b,ab using Nat.le_induction with
  | base => omega
  | succ b hab ih =>
    by_cases h : z<start b
    · obtain ⟨i,h1,h2,h3,h4⟩ := ih h
      exact ⟨i,h1,by omega,h3,h4⟩
    · exact ⟨b,hab,by omega,by omega,u⟩

def hull (s : Bool) (l u : ℕ) : ℤ :=
  if u<8192 then 0 else
  let a := indexOf (max 8192 l)
  let b := indexOf u+1
  let v : ℤ := if l<8192 then 0 else -10000000
  if a≤b ∧ b≤592 ∧ start a ≤ max 8192 l ∧ u<start b then sweep s (b-a) a v
  else sweep s 592 0 0

def signedValue (s : Bool) (x : ℝ) := if s then x else -x

set_option maxRecDepth 12000 in
theorem hull_ok (hm : tightMass) (hc : covered) (s : Bool) {z l u : ℕ} (lz : l≤z) (zu : z≤u)
    (maxU : u<1073741824) : signedValue s (residual 8192 z*units) ≤ (hull s l u:ℝ) := by
  have tiny (h : z<8192) : signedValue s (residual 8192 z*units)=0 := by
    rw [residual_vanish _ _ h.le,zero_mul];cases s <;> simp [signedValue]
  unfold hull
  by_cases hu : u<8192
  · simp only [if_pos hu,Int.cast_zero,tiny (zu.trans_lt hu),le_refl]
  rw [if_neg hu]
  dsimp only
  split
  next hp =>
    by_cases hz : z<8192
    · rw [tiny hz,if_pos (lz.trans_lt hz)]
      exact_mod_cast sweep_base s _ _ 0
    · have hf := find_cell z _ _ hp.1 (hp.2.2.1.trans (max_le (by omega) lz)) (zu.trans_lt hp.2.2.2)
      obtain ⟨i,al,ih,ll,uu⟩ := hf
      have f := signed_cell hm hc (ih.trans_le hp.2.1) ll uu
      have v : signedValue s (residual 8192 z*units) ≤ (value s i:ℝ) := by
        cases s <;> simp [signedValue,value] <;> linarith [f.1,f.2]
      apply v.trans
      exact_mod_cast sweep_at s _ al (show i < indexOf (max 8192 l)+(indexOf u+1-indexOf (max 8192 l)) by omega)
  next _ =>
    by_cases hz : z<8192
    · rw [tiny hz];exact_mod_cast sweep_base s 592 0 0
    · obtain ⟨i,al,ih,ll,uu⟩ := find_cell z 0 592 (by decide) (by change 8192≤z;omega) (by change z<1073741824;omega)
      have f := signed_cell hm hc ih ll uu
      have v : signedValue s (residual 8192 z*units) ≤ (value s i:ℝ) := by
        cases s <;> simp [signedValue,value] <;> linarith [f.1,f.2]
      exact v.trans (by exact_mod_cast sweep_at s (0:ℤ) al (by omega : i<0+592))

def smallCharge (s : Bool) (l u k : ℕ) : ℤ :=
  if selected s k then -((-(hull s (l/k) (u/k)*(scale:ℤ)))/(k:ℤ)) else 0

theorem ceil_div (v : ℤ) {k : ℕ} (hk : 0<k) : (v:ℝ)/k ≤ ((-((-v)/(k:ℤ)) : ℤ):ℝ) := by
  have kr : (0:ℝ)<k := by exact_mod_cast hk
  apply (div_le_iff₀ kr).mpr
  have h := Int.ediv_mul_le (-v) (by exact_mod_cast hk.ne' : (k:ℤ)≠0)
  push_cast
  exact_mod_cast (show v ≤ -((-v)/(k:ℤ))*(k:ℤ) by nlinarith only [h])

theorem small_bound (hm : tightMass) (hc : covered) (s : Bool) {l u x k : ℕ} (lk : 0<k)
    (lx : l≤x) (xu : x≤u) (um : u<1073741824) :
    weight s k * signedValue s (residual 8192 (x/k)*units) * scale ≤ (smallCharge s l u k:ℝ) := by
  unfold weight smallCharge
  split_ifs with hs
  · have h := hull_ok hm hc s (Nat.div_le_div_right lx) (Nat.div_le_div_right xu) ((Nat.div_le_self u k).trans_lt um)
    calc
      _ ≤ (k:ℝ)⁻¹*(hull s (l/k) (u/k):ℝ)*scale := by gcongr
      _ = ((hull s (l/k) (u/k)*(scale:ℤ):ℤ):ℝ)/k := by push_cast;ring
      _ ≤ _ := ceil_div _ lk
  · simp

end OddMobius.Weighted.Grid

namespace OddMobius.Weighted.Grid
open Finset Real Packed

theorem quotient_band {i j x t : ℕ} (ij : i≤j) (xl : 8192*2^j≤x)
    (xu : x<8192*2^(j+1)) (tl : 8192*2^i≤t) (tu : t<8192*2^(i+1)) :
    2^((j-i)-1)-1 ≤ x/(t+1) ∧ x/(t+1) ≤ 2^((j-i)+1) := by
  let d := j-i
  have jd : j=i+d := by dsimp [d];omega
  have lower := xl
  have upper := xu
  rw [jd,pow_add] at lower
  rw [jd,Nat.add_assoc,pow_add] at upper
  change 2^(d-1)-1 ≤ x/(t+1) ∧ x/(t+1) ≤ 2^(d+1)
  constructor
  · rcases Nat.eq_zero_or_pos d with dz|dp
    · simp [dz]
    · have e : 2^d=2*2^(d-1) := by
        have h : d=(d-1)+1 := by omega
        conv_lhs => rw [h,pow_succ,Nat.mul_comm]
      have ht : t+1≤8192*2^i*2 := by simpa [pow_succ,Nat.mul_assoc] using tu
      have hl := Nat.mul_le_mul_right (2^(d-1)) ht
      rw [e] at lower
      have hq : 2^(d-1) ≤ x/(t+1) := (Nat.le_div_iff_mul_le (Nat.zero_lt_succ t)).mpr (by
        calc
          2^(d-1)*(t+1) = (t+1)*2^(d-1) := Nat.mul_comm _ _
          _ ≤ (8192*2^i*2)*2^(d-1) := hl
          _ = 8192*(2^i*(2*2^(d-1))) := by ring
          _ ≤ x := lower)
      omega
  · have h := Nat.mul_le_mul_right (2^(d+1)) (tl.trans (Nat.le_succ _))
    have hal : x < 2^(d+1)*(t+1) := calc
      _ < 8192*(2^i*2^(d+1)) := upper
      _ = (8192*2^i)*2^(d+1) := by ring
      _ ≤ (t+1)*2^(d+1) := h
      _ = _ := Nat.mul_comm _ _
    exact ((Nat.div_lt_iff_lt_mul (Nat.zero_lt_succ t)).mpr hal).le

theorem log_grid (j x : ℕ) (hx : x<8192*2^(j+1)) (hp : 0<x) :
    log (x:ℝ) ≤ (j+14:ℕ)*(693148/1000000:ℝ) := by
  have hn : x ≤ 2^(j+14) := by
    have h : (2:ℕ)^(j+14) = 8192*2^(j+1) := by
      rw [show j+14=13+(j+1) by omega,pow_add]
      rfl
    rw [h];omega
  have hh := log_le_log (show (0:ℝ)<x by exact_mod_cast hp) (show (x:ℝ)≤(2:ℝ)^(j+14) by exact_mod_cast hn)
  rw [log_pow] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [log_two_lt_d9]) (Nat.cast_nonneg _))

end OddMobius.Weighted.Grid

namespace OddMobius.Weighted.Grid
open Packed Finset Real
def residualLimit : ℕ → ℕ
  | 0 => 50821
  | 1 => 31081
  | 2 => 11840
  | 3 => 7155
  | 4 => 5904
  | 5 => 3244
  | 6 => 43423
  | 7 => 22242
  | 8 => 11651
  | 9 => 6356
  | 10 => 3708
  | 11 => 2384
  | 12 => 1722
  | 13 => 1391
  | 14 => 1226
  | 15 => 1143
  | 16 => 1102
  | _ => 0

def localBound (j i : ℕ) : Prop :=
  (start i < 8192*2^(j+1) ∧ 8192*2^j < start (i+1)) →
    -(residualLimit j:ℤ) ≤ (bounds i).1 ∧ (bounds i).2 ≤ residualLimit j
instance (j i : ℕ) : Decidable (localBound j i) := by unfold localBound;infer_instance
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedEnvelopeGroup0 :
    (∀ i : Fin 592, localBound 0 i.val) ∧
    (∀ i : Fin 592, localBound 1 i.val) ∧
    (∀ i : Fin 592, localBound 2 i.val) ∧
    (∀ i : Fin 592, localBound 3 i.val) ∧
    (∀ i : Fin 592, localBound 4 i.val) ∧
    (∀ i : Fin 592, localBound 5 i.val) ∧
    (∀ i : Fin 592, localBound 6 i.val) ∧
    (∀ i : Fin 592, localBound 7 i.val) ∧
    (∀ i : Fin 592, localBound 8 i.val) ∧
    (∀ i : Fin 592, localBound 9 i.val) ∧
    (∀ i : Fin 592, localBound 10 i.val) ∧
    (∀ i : Fin 592, localBound 11 i.val) := by
  exact ⟨(by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedEnvelopeGroup1 :
    (∀ i : Fin 592, localBound 12 i.val) ∧
    (∀ i : Fin 592, localBound 13 i.val) ∧
    (∀ i : Fin 592, localBound 14 i.val) ∧
    (∀ i : Fin 592, localBound 15 i.val) ∧
    (∀ i : Fin 592, localBound 16 i.val) := by
  exact ⟨(by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel)⟩

theorem local_bound {j : ℕ} (hj : j<17) (i : Fin 592) : localBound j i.val := by
  interval_cases j
  · exact checkedEnvelopeGroup0.1 i
  · exact checkedEnvelopeGroup0.2.1 i
  · exact checkedEnvelopeGroup0.2.2.1 i
  · exact checkedEnvelopeGroup0.2.2.2.1 i
  · exact checkedEnvelopeGroup0.2.2.2.2.1 i
  · exact checkedEnvelopeGroup0.2.2.2.2.2.1 i
  · exact checkedEnvelopeGroup0.2.2.2.2.2.2.1 i
  · exact checkedEnvelopeGroup0.2.2.2.2.2.2.2.1 i
  · exact checkedEnvelopeGroup0.2.2.2.2.2.2.2.2.1 i
  · exact checkedEnvelopeGroup0.2.2.2.2.2.2.2.2.2.1 i
  · exact checkedEnvelopeGroup0.2.2.2.2.2.2.2.2.2.2.1 i
  · exact checkedEnvelopeGroup0.2.2.2.2.2.2.2.2.2.2.2 i
  · exact checkedEnvelopeGroup1.1 i
  · exact checkedEnvelopeGroup1.2.1 i
  · exact checkedEnvelopeGroup1.2.2.1 i
  · exact checkedEnvelopeGroup1.2.2.2.1 i
  · exact checkedEnvelopeGroup1.2.2.2.2 i

theorem residual_at (hm : tightMass) (hc : covered) {j z : ℕ} (hj : j<17)
    (lo : 8192*2^j≤z) (hi : z<8192*2^(j+1)) :
    |residual 8192 z| ≤ (residualLimit j:ℝ)/10000000 := by
  have startZ : 8192≤z := (Nat.le_mul_of_pos_right _ (pow_pos (by decide) _)).trans lo
  have endZ : z<1073741824 := by
    have p := Nat.pow_le_pow_right (n:=2) (by decide) (show j+1 ≤ 17 by omega)
    omega
  obtain ⟨i,_,ih,hl,hu⟩ := find_cell z 0 592 (by decide) startZ endZ
  obtain ⟨l,u⟩ := signed_cell hm hc ih hl hu
  have h := local_bound hj ⟨i,ih⟩ ⟨hl.trans_lt hi,lo.trans_lt hu⟩
  have al : -(residualLimit j:ℝ) ≤ (bounds i).1 := by exact_mod_cast h.1
  have au : ((bounds i).2:ℝ) ≤ residualLimit j := by exact_mod_cast h.2
  rw [abs_le]
  norm_num only [units,Nat.cast_ofNat] at l u
  constructor <;> linarith only [l,u,al,au]

theorem limit_cap (j : ℕ) (hj : j<17) : residualLimit j≤100000 := by
  interval_cases j <;> decide

theorem global_cap (hm : tightMass) (hc : covered) (z : ℕ) (lo : 8192≤z) (hi : z<1000000000) :
    |residual 8192 z| ≤ 1/100 := by
  obtain ⟨j,hj,l,u⟩ := band_index 8192 z 17 lo (by change z<1073741824;omega)
  have h := residual_at hm hc hj l u
  have hlim : (residualLimit j:ℝ)≤100000 := by exact_mod_cast limit_cap j hj
  linarith

theorem small_boundary (hm : tightMass) (hc : covered) (x : ℕ) (hx : x<1000000000) :
    |boundary (residual 8192) inverseWeight x| ≤ 3/100000 := by
  have h := boundary_bound 8192 x (by decide) (1/100) (by norm_num) (fun z lo hi => global_cap hm hc z lo (hi.trans_lt hx))
  have hlog : log (x:ℝ)≤21 := by
    rcases Nat.eq_zero_or_pos x with rfl|hp
    · norm_num
    have hh := log_grid 16 x (by change x<1073741824;omega) hp
    norm_num at hh
    linarith
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h,hlog]

end OddMobius.Weighted.Grid

namespace OddMobius.Weighted
open Finset Real

structure State where
  sumBox : Box
  lower : ℤ
deriving DecidableEq, Inhabited

def State.Fits (s : State) (n : ℕ) :=
  s.sumBox.Fits (partialSum f n) ∧ (s.lower:ℝ) ≤ moment n*Q

def State.next (s : State) (n : ℕ) : State :=
  ⟨s.sumBox.plus (.round (row (n+1)).1),s.lower+credit n s.sumBox.low⟩

theorem State.next_fits (s : State) {n : ℕ} (hn : 0<n) (h : s.Fits n) : (s.next n).Fits (n+1) := by
  have hs := Box.plus_fits h.1 (Box.round_fits (row (n+1)).1)
  have r : ((row (n+1)).1:ℝ) = f (n+1) := (arithRow_spec _ _ (Nat.lt_succ_self _)).1
  rw [r] at hs
  have ht := credit_bound n hn _ h.1.1
  constructor
  · change (s.sumBox.plus _).Fits (partialSum f (n+1))
    rw [show partialSum f (n+1) = partialSum f n + f (n+1) from sum_Icc_succ_top (by omega) _]
    exact hs
  · change ((s.lower+credit n s.sumBox.low:ℤ):ℝ) ≤ moment (n+1)*Q
    rw [Int.cast_add,moment_succ,add_mul]
    exact add_le_add h.2 ht

def good (n : ℕ) (s : State) : Bool :=
  decide (n<3000 ∨ (1000*s.sumBox.high ≤ 6*(Q:ℤ) ∧ 131*(Q:ℤ) ≤ 100*s.lower))

theorem good_spec {n : ℕ} {s : State} (hn : 3000 ≤ n) (hs : s.Fits n) (hg : good n s) :
    partialSum f n ≤ 6/1000 ∧ 131/100 ≤ moment n := by
  have hi := of_decide_eq_true hg
  obtain hh|⟨hu,hl⟩ := hi
  · omega
  have U : 1000*(s.sumBox.high:ℝ) ≤ 6*(Q:ℝ) := by exact_mod_cast hu
  have L : 131*(Q:ℝ) ≤ 100*(s.lower:ℝ) := by exact_mod_cast hl
  have ⟨⟨_,h0⟩,h1⟩ := hs
  norm_num [Q] at U L h0 h1
  constructor <;> linarith

def run : ℕ → ℕ → State → State × Bool
  | 0, _, s => (s,true)
  | l+1, n, s =>
    let s' := s.next n
    let r := run l (n+1) s'
    (r.1, good (n+1) s' && r.2)

theorem run_spec (l n : ℕ) (s : State) (hn : 0<n) (hs : s.Fits n) :
    (run l n s).1.Fits (n+l) ∧ ((run l n s).2 = true → ∀ x, n<x → x≤n+l → 3000≤x →
      partialSum f x ≤ 6/1000 ∧ 131/100 ≤ moment x) := by
  induction l generalizing n s with
  | zero => exact ⟨by simpa [run] using hs,by intro h x hx hx'; omega⟩
  | succ l ih =>
    have hh := ih (n+1) (s.next n) (by omega) (s.next_fits hn hs)
    rw [show n+(l+1)=n+1+l by omega]
    refine ⟨hh.1,?_⟩
    intro h x hx hu hlo
    have h0 : good (n+1) (s.next n) = true ∧ (run l (n+1) (s.next n)).2 = true := Bool.and_eq_true_iff.mp h
    rcases eq_or_lt_of_le (show n+1 ≤ x by omega) with rfl|hlt
    · exact good_spec hlo (s.next_fits hn hs) h0.1
    · exact hh.2 h0.2 x hlt hu hlo

def first : State := ⟨⟨Q,Q⟩,0⟩

theorem first_fits : first.Fits 1 := by
  norm_num [State.Fits,Box.Fits,first,partialSum,moment,negLogSum,f,Q]

theorem lower_of_bounds {n : ℕ} (h : partialSum f n ≤ 6/1000 ∧ 131/100 ≤ moment n)
    (hl : log (n:ℝ) ≤ 15) : 61/50 ≤ negLogSum n := by
  have hi := mul_le_mul_of_nonneg_right h.1 (log_natCast_nonneg n)
  have h2 := h.2
  unfold moment at h2
  linarith

end OddMobius.Weighted

namespace OddMobius.Weighted
open Real
def state : ℕ → State
  | 0 => ⟨⟨1099511627776,1099511627776⟩,0⟩
  | 1 => ⟨⟨3259014050,3259014870⟩,1442830580850⟩
  | 2 => ⟨⟨-4615903282,-4615901632⟩,1441968246486⟩
  | 3 => ⟨⟨-1383685047,-1383682568⟩,1441701480701⟩
  | 4 => ⟨⟨2117876975,2117880284⟩,1441443829896⟩
  | _ => first
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem step0 : run 2048 1 (state 0) = (state 1,true) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem step1 : run 2048 2049 (state 1) = (state 2,true) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem step2 : run 2048 4097 (state 2) = (state 3,true) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem step3 : run 2048 6145 (state 3) = (state 4,true) := by decide +kernel
theorem step (i : Fin 4) : run 2048 (1+2048*i.val) (state i.val) = (state (i.val+1),true) := by
  fin_cases i
  · exact step0
  · exact step1
  · exact step2
  · exact step3
theorem state_fits (i : ℕ) (hi : i≤4) : (state i).Fits (1+2048*i) := by
  induction i with
  | zero => exact first_fits
  | succ i ih =>
    have hh := (run_spec 2048 (1+2048*i) (state i) (by omega) (ih (by omega))).1
    have hs := step ⟨i,by omega⟩
    change run 2048 (1+2048*i) (state i) = (state (i+1),true) at hs
    rw [hs] at hh
    convert hh using 1 <;> omega
theorem moment_bound {n : ℕ} (hl : 3000≤n) (hu : n≤8193) :
    partialSum f n ≤ 6/1000 ∧ 131/100 ≤ moment n := by
  let i := (n-2)/2048
  have hi : i < 4 := by dsimp [i]; omega
  have h0 := (run_spec 2048 (1+2048*i) (state i) (by omega) (state_fits i hi.le)).2
  have hs := step ⟨i,hi⟩
  change run 2048 (1+2048*i) (state i) = (state (i+1),true) at hs
  rw [hs] at h0
  exact h0 rfl n (by dsimp [i];omega) (by dsimp [i];omega) hl
theorem first_weighted {n : ℕ} (hl : 3000≤n) (hu : n≤8193) : 61/50 ≤ negLogSum n := by
  apply lower_of_bounds (moment_bound hl hu)
  have hn : (n:ℝ) ≤ (2:ℝ)^14 := by exact_mod_cast (show n ≤ 2^14 by norm_num;omega)
  have hh := log_le_log (show (0:ℝ)<n by exact_mod_cast (by omega : 0<n)) hn
  rw [log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))
  linarith only [hh,h2]
end OddMobius.Weighted

namespace OddMobius.Weighted.Grid
open Finset Packed Sieve

def bigCharge (l u i : ℕ) : ℤ :=
  let a := start i
  let b := start (i+1)-1
  if cut u a ≤ cut l (b+1) then 0 else cost l u a b (bounds i).1 (bounds i).2

def price (l u : ℕ) : ℤ :=
  (∑ k ∈ Icc 1 31, (smallCharge true l u k + smallCharge false l u k)) +
    ∑ i ∈ range 592,bigCharge l u i

theorem split_intervals (w : ℕ → ℝ) (a b c : ℕ) (hab : a≤b) (hbc : b≤c) :
    ∑ k ∈ Ioc a c,w k = (∑ k ∈ Ioc a b,w k) + ∑ k ∈ Ioc b c,w k := by
  have h : Ioc a c=Ioc a b ∪ Ioc b c := by ext k;simp;omega
  rw [h,sum_union]
  exact disjoint_left.mpr (fun k hk hk' => (mem_Ioc.mp hk').1.not_ge (mem_Ioc.mp hk).2)

set_option maxRecDepth 16000 in
theorem prefix_price (hm : tightMass) (hc : covered) {l u x : ℕ} (hx : 8192<x) (lx : l≤x) (xu : x≤u)
    (cap : u<1000000000) (ok : ∀ i<122071, progression i=true) :
    partialSum f x * units * scale ≤ (price l u:ℝ) := by
  let w := fun k => inverseWeight k*residual 8192 (x/k)
  have hsum : partialSum f x = ∑ k ∈ Icc 1 (cut x 8192),w k := by
    have h := residual_formula (partialSum (truncated 8192)) (by omega : 0<x)
    rw [truncate_large 8192 x hx,sub_zero] at h
    rw [h]
    simp_rw [← model_transform]
    change (∑ k ∈ Icc 1 x,w k) = _
    symm
    apply sum_subset
    · have hh := Nat.div_le_self x 8192
      exact Icc_subset_Icc_right (show cut x 8192≤x by unfold cut;omega)
    · intro k hk hn
      have hk0 := (mem_Icc.mp hk).1
      have he : x/8192<k := by
        by_contra! hl
        exact hn (mem_Icc.mpr ⟨hk0,hl.trans (le_max_right _ _)⟩)
      have hh : x/k<8192 := (Nat.div_lt_iff_lt_mul hk0).mpr (by simpa [mul_comm] using (Nat.div_lt_iff_lt_mul (by decide : 0<8192)).mp he)
      simp [w,residual_vanish _ _ hh.le]
  have small : (∑ k ∈ Icc 1 31,w k)*units*scale ≤ ((∑ k ∈ Icc 1 31,(smallCharge true l u k + smallCharge false l u k):ℤ):ℝ) := by
    rw [sum_mul,sum_mul,Int.cast_sum]
    apply sum_le_sum
    intro k hk
    have hp := (mem_Icc.mp hk).1
    have a := small_bound hm hc true hp lx xu (by omega)
    have b := small_bound hm hc false hp lx xu (by omega)
    simp only [signedValue,if_true,Bool.false_eq_true,if_false] at a b
    rw [Int.cast_add]
    dsimp only [w]
    rw [split_weight k hp]
    linarith only [a,b]
  have dec (i : ℕ) (hi : i<592) : cut x (start (i+1))≤cut x (start i) :=
    max_le_max_left _ (Nat.div_le_div_left (cell_spec i hi).2.1.le (cell_spec i hi).1)
  have inc (n : ℕ) (hn : n≤592) :
      ∑ k ∈ Ioc (cut x (start n)) (cut x (start 0)),w k =
        ∑ i ∈ range n, ∑ k ∈ Ioc (cut x (start (i+1))) (cut x (start i)),w k := by
    induction n with
    | zero => simp
    | succ n ih =>
      have mono : cut x (start n) ≤ cut x (start 0) := by
        apply max_le_max_left
        apply Nat.div_le_div_left _ (by decide : 0<start 0)
        change 8192 ≤ start n
        unfold start
        split_ifs with h
        · omega
        · have hp : 0<(2:ℕ)^((n-504)/8) := pow_pos (by decide) _
          nlinarith [Nat.zero_le ((n-504)%8)]
      rw [split_intervals _ _ _ _ (dec n (by omega)) mono,ih (by omega),sum_range_succ,add_comm]
  have big (i : ℕ) (hi : i<592) : (∑ k ∈ Ioc (cut x (start (i+1))) (cut x (start i)),w k)*units*scale ≤ (bigCharge l u i:ℝ) := by
    have h := cell_spec i hi
    have hn : 0<start (i+1) := h.1.trans h.2.1
    have e : start (i+1)-1+1=start (i+1) := by omega
    dsimp only [bigCharge]
    rw [e]
    split_ifs with skip
    · have ll : cut l (start (i+1)) ≤ cut x (start (i+1)) := max_le_max_left _ (Nat.div_le_div_right lx)
      have uu : cut x (start i) ≤ cut u (start i) := max_le_max_left _ (Nat.div_le_div_right xu)
      have eq : cut x (start (i+1))=cut x (start i) := le_antisymm (dec i hi) (uu.trans (skip.trans ll))
      simp [eq]
    · have hh := piece_cost (residual 8192) (S:=units) (a:=start i) (b:=start (i+1)-1) h.1 (by rw [e];exact h.2.1.le) lx xu
        (fun z h1 h2 => signed_cell hm hc hi h1 (by omega))
      rw [e] at hh
      apply hh
      intro k hk
      have startGe : 8192 ≤ start i := by
        unfold start;split_ifs with hc
        · omega
        · have hp : 0<(2:ℕ)^((i-504)/8) := pow_pos (by decide) _
          nlinarith [Nat.zero_le ((i-504)%8)]
      have hdiv : u/start i ≤ u/8192 := Nat.div_le_div_left startGe (by decide : 0<8192)
      unfold cut at hk
      exact ok k (by omega)
  have bigsum := sum_le_sum (s:=range 592) (fun i hi => big i (mem_range.mp hi))
  simp only [← sum_mul,← inc 592 le_rfl] at bigsum
  have last : cut x (start 592) = 31 := by
    change max 31 (x/1073741824)=31
    omega
  change _ ≤ ∑ i ∈ range 592, (bigCharge l u i:ℝ) at bigsum
  rw [last] at bigsum
  change (∑ k ∈ Ioc 31 (cut x 8192),w k)*units*scale ≤ _ at bigsum
  rw [hsum,sum_split w (show 31 ≤ cut x 8192 from le_max_left _ _),add_mul,add_mul,price,Int.cast_add]
  exact add_le_add small (by simpa only [Int.cast_sum] using bigsum)

end OddMobius.Weighted.Grid

namespace OddMobius.Weighted.Grid
open Real Sieve

theorem sufficient {x j l u m : ℕ} (hmo : (m:ℝ) ≤ moment x*10000000)
    (ha : partialSum f x * units * scale ≤ (price l u:ℝ))
    (hlog : log (x:ℝ) ≤ (j+14:ℕ)*(693148/1000000:ℝ))
    (hn : (12200000:ℤ)*16777216*10000000 + max 0 (price l u)*((j+14:ℕ)*6931480:ℕ) ≤
      (m:ℤ)*16777216*10000000) :
    61/50 ≤ negLogSum x := by
  let p := max 0 (price l u)
  have hpos : (0:ℝ)≤p := by exact_mod_cast le_max_left 0 (price l u)
  have hh : (price l u:ℝ)≤p := by exact_mod_cast le_max_right 0 (price l u)
  have a : partialSum f x ≤ (p:ℝ)/(16777216*10000000) := by
    norm_num only [Sieve.scale,units,Nat.cast_ofNat] at ha
    linarith only [ha,hh]
  have v := mul_le_mul a hlog (log_natCast_nonneg _) (div_nonneg hpos (by norm_num))
  have hnum : (12200000:ℝ)*16777216*10000000+(p:ℝ)*((j+14:ℕ)*6931480:ℕ) ≤ (m:ℝ)*16777216*10000000 := by exact_mod_cast hn
  push_cast at v hnum
  unfold moment at hmo
  linarith only [hmo,v,hnum]

end OddMobius.Weighted.Grid

namespace OddMobius.Weighted.Grid
open Finset Real Packed Sieve

noncomputable def loss (C : ℕ → ℕ) (j : ℕ) : ℝ :=
  ∑ i ∈ range (j+1), ((residualLimit i:ℝ)/10000000) * ((C (j-i):ℝ)/10000000)

theorem moment_lower (hm : tightMass) (hc : covered) (C : ℕ→ℕ)
    (cv : ∀ d k, d<17 → 2^(d-1)-1≤k → k≤2^(d+1) → k≤122070 →
      |∑ n ∈ Icc 1 k,inverseWeight n| ≤ (C d:ℝ)/10000000)
    {x j : ℕ} (hx : 8192<x) (cap : x<1000000000) (hj : j<17)
    (xl : 8192*2^j≤x) (xu : x<8192*2^(j+1)) :
    (131/100:ℝ)-3/100000-loss C j*(694/1000) ≤ moment x := by
  let b := fun i => (residualLimit i:ℝ)/10000000
  let c := fun i => (C i:ℝ)/10000000
  have h := grid_moment (Y:=8192) (x:=x) (j:=j) (by decide) hx xu.le b c
    (fun i => by dsimp [b];positivity) (fun i => by dsimp [c];positivity)
    (fun i hij t ht _ => residual_at hm hc (hij.trans_lt hj) (mem_Ico.mp ht).1 (mem_Ico.mp ht).2)
    (fun i hij t ht _ => ?_) (3/100000) (small_boundary hm hc x cap)
  · have e : (∑ i ∈ range (j+1),b i*c (j-i)) = loss C j := rfl
    rw [e] at h
    have pos : 0 ≤ loss C j := by unfold loss; positivity
    have hl : log 2 ≤ 694/1000 := by linarith only [log_two_lt_d9]
    have he := mul_le_mul_of_nonneg_left hl pos
    have hstart := (moment_bound (n:=8193) (by decide) (by decide)).2
    change 131/100 ≤ moment (8192+1) at hstart
    linarith only [h,hstart,he]
  · have q := quotient_band hij xl xu (mem_Ico.mp ht).1 (mem_Ico.mp ht).2
    have hl : 8192≤t+1 := ((Nat.le_mul_of_pos_right 8192 (pow_pos (by decide) i)).trans (mem_Ico.mp ht).1).trans (Nat.le_succ t)
    have hq : x/(t+1)≤x/8192 := Nat.div_le_div_left hl (by decide)
    exact cv (j-i) _ (by omega) q.1 q.2 (by omega)

theorem original_weighted (x : ℕ) :
    -(∑ j ∈ (Ioc 0 x).filter (fun j=>j.Coprime 2), (ArithmeticFunction.moebius j:ℝ)/j.totient * log j) = negLogSum x := by
  rw [sum_filter]
  have e : Ioc 0 x=Icc 1 x := by ext; simp;omega
  simp [negLogSum,e,f,ite_mul]

end OddMobius.Weighted.Grid

namespace OddMobius.Weighted.Grid
open Finset Real Packed Sieve

def tally (C : ℕ→ℕ) (j : ℕ) : ℕ := ∑ i ∈ range (j+1), residualLimit i*C (j-i)

theorem loss_exact (C : ℕ→ℕ) (j : ℕ) :
    loss C j = (tally C j:ℝ)/(10000000*10000000) := by
  unfold loss tally
  push_cast
  rw [sum_div]
  apply sum_congr rfl
  intro i _
  ring

theorem threshold (hm : tightMass) (hc : covered) (C : ℕ→ℕ)
    (cv : ∀ d k, d<17 → 2^(d-1)-1≤k → k≤2^(d+1) → k≤122070 →
      |∑ n ∈ Icc 1 k,inverseWeight n| ≤ (C d:ℝ)/10000000)
    (ok : ∀ i<122071, progression i=true)
    {x j l u m : ℕ} (hx : 8192<x) (lx : l≤x) (xu : x≤u) (cap : u<1000000000)
    (jh : j<17) (xl : 8192*2^j≤l) (uh : u<8192*2^(j+1))
    (floorOk : m*1000*10000000+694*tally C j ≤ 13099700*1000*10000000)
    (priceOk : (12200000:ℤ)*16777216*10000000 + max 0 (price l u)*((j+14:ℕ)*6931480:ℕ) ≤
      (m:ℤ)*16777216*10000000) : 61/50 ≤ negLogSum x := by
  have mom := moment_lower hm hc C cv hx (xu.trans_lt cap) jh (xl.trans lx) (xu.trans_lt uh)
  rw [loss_exact] at mom
  have hf : (m:ℝ)*1000*10000000+694*(tally C j:ℝ) ≤ 13099700*1000*10000000 := by exact_mod_cast floorOk
  apply sufficient (m:=m) (j:=j) (l:=l) (u:=u) (by linarith only [hf,mom]) (prefix_price hm hc hx lx xu cap ok)
    (log_grid j x (xu.trans_lt uh) (by omega)) priceOk

end OddMobius.Weighted.Grid

namespace OddMobius.Factors

/-- Product of the primes up to the square root of the largest tabulated argument. -/
def primorial : ℕ := 33145029365917644537041586451002838777754047982048976093256545773949681076083753038263261851007891975336318712022358509317861766127318306017798990

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem small_factor : ∀ p : Fin 363, p.val.Prime → primorial%p.val=0 := by decide +kernel

def first (n : ℕ) : ℕ :=
  if n < 2 ∨ 131072 < n then n.minFac else
    let g := Nat.gcd n primorial
    if g=1 then n else g.minFac

theorem first_eq (n : ℕ) : first n=n.minFac := by
  dsimp only [first]
  split_ifs with h hg
  · rfl
  · have kn : 2≤n := by omega
    by_cases hp : n.Prime
    · exact hp.minFac_eq.symm
    · have hs := Nat.minFac_sq_le_self (by omega : 0<n) hp
      have hsmall : n.minFac<363 := by nlinarith only [hs,show n≤131072 by omega]
      have pm := Nat.minFac_prime (by omega : n≠1)
      have hd : n.minFac ∣ primorial := Nat.dvd_of_mod_eq_zero (small_factor ⟨_,hsmall⟩ pm)
      have dv := Nat.dvd_gcd (Nat.minFac_dvd n) hd
      rw [hg] at dv
      exact False.elim (pm.not_dvd_one dv)
  · let g := Nat.gcd n primorial
    have hn : 2≤n := by omega
    have hgn : g ∣ n := Nat.gcd_dvd_left _ _
    have hn0 : 0<n := by omega
    have hg1 : g≠1 := hg
    have lg := Nat.minFac_prime hg1
    have lower := Nat.minFac_le_of_dvd lg.two_le ((Nat.minFac_dvd g).trans hgn)
    apply le_antisymm _ lower
    by_cases hn' : n.Prime
    · have e : g=n := ((Nat.dvd_prime hn').mp hgn).resolve_left hg1
      change g.minFac ≤ n.minFac
      rw [e]
    · have hs := Nat.minFac_sq_le_self hn0 hn'
      have hsmall : n.minFac<363 := by nlinarith only [hs,show n≤131072 by omega]
      have pm := Nat.minFac_prime (by omega : n≠1)
      have hd : n.minFac ∣ primorial := Nat.dvd_of_mod_eq_zero (small_factor ⟨_,hsmall⟩ pm)
      exact Nat.minFac_le_of_dvd pm.two_le (Nat.dvd_gcd (Nat.minFac_dvd n) hd)

end OddMobius.Factors

namespace OddMobius.Weighted
open Finset

def between (m : MassBox) : Bool :=
  decide (660045*(Q:ℤ) ≤ 1000000*m.signed.low ∧ 1000000*m.signed.high ≤ 660245*(Q:ℤ))

def curve : ℕ → ℕ → MassBox → MassBox × Bool
  | 0,_,m => (m,true)
  | n+1,k,m =>
    let m' := m.plus (rowMass (k+1))
    let tail := curve n (k+1) m'
    (tail.1,between m' && tail.2)

theorem curve_eq (n k : ℕ) (m : MassBox) : (curve n k m).1 = massWalk n k m := by
  induction n generalizing k m with
  | zero => rfl
  | succ n ih => exact ih _ _

theorem curve_bounds (n k : ℕ) (m : MassBox) (hm : m.Fits (partialSum h k) (absPartial k))
    (ok : (curve n k m).2 = true) :
    ∀ x, k < x → x ≤ k+n → 660045/1000000 ≤ partialSum h x ∧ partialSum h x ≤ 660245/1000000 := by
  induction n generalizing k m with
  | zero => intros;omega
  | succ n ih =>
    have hv : between (m.plus (rowMass (k+1))) = true ∧
      (curve n (k+1) (m.plus (rowMass (k+1)))).2 = true := Bool.and_eq_true_iff.mp ok
    have hh := massWalk_fits 1 k m hm
    change (m.plus (rowMass (k+1))).Fits (partialSum h (k+1)) (absPartial (k+1)) at hh
    intro x hs htop
    rcases eq_or_lt_of_le (show k+1 ≤ x by omega) with rfl|hx
    · have hl := of_decide_eq_true hv.1
      have l : 660045*(Q:ℝ) ≤ 1000000*((m.plus (rowMass (k+1))).signed.low:ℝ) := by exact_mod_cast hl.1
      have u : 1000000*((m.plus (rowMass (k+1))).signed.high:ℝ) ≤ 660245*(Q:ℝ) := by exact_mod_cast hl.2
      have ⟨fit,_⟩ := hh
      obtain ⟨fitL,fitU⟩ := fit
      norm_num [Q] at l u fitL fitU
      constructor <;> linarith
    · exact ih _ _ hh hv.2 x hx (by omega)
end OddMobius.Weighted

namespace OddMobius.Weighted.Reciprocal

def datum : ℕ → ℕ → Bool × ℕ
  | 0,_ => (false,0)
  | fuel+1,n =>
    if n=1 then (false,1) else if n%2=0 then (false,0) else
    let p := Factors.first n
    let e := Nat.maxPowDvdDiv p n
    let r := datum fuel e.2
    (!r.1,(p^e.1*(p-1))*r.2)

def rational (r : Bool × ℕ) : ℚ := if r.1 then -(r.2:ℚ)⁻¹ else (r.2:ℚ)⁻¹

theorem rational_eq (fuel n : ℕ) : rational (datum fuel n) = (arithRow fuel n).2 := by
  induction fuel generalizing n with
  | zero => simp [rational,datum,arithRow]
  | succ f ih =>
    by_cases e : n=1
    · simp [rational,datum,arithRow,e]
    by_cases v : n%2=0
    · simp [rational,datum,arithRow,e,v]
    simp only [datum,arithRow,if_neg e,if_neg v,Factors.first_eq]
    rw [←ih]
    generalize datum f (Nat.maxPowDvdDiv n.minFac n).2=r
    rcases r with ⟨sg,d⟩
    cases sg <;> simp [rational,Nat.cast_mul,mul_inv_rev,div_eq_mul_inv] <;> ring

def box (r : Bool × ℕ) : MassBox :=
  let l : ℤ := (Q:ℤ)/(r.2:ℤ)
  let u : ℤ := -((-(Q:ℤ))/(r.2:ℤ))
  if r.1 then ⟨⟨-u,-l⟩,l⟩ else ⟨⟨l,u⟩,l⟩

theorem box_eq (r : Bool × ℕ) :
    box r = ⟨Box.round (rational r),(Box.round |rational r|).low⟩ := by
  rcases r with ⟨s,d⟩
  have h : 0 ≤ (d:ℚ)⁻¹ := by positivity
  have he : (d:ℚ)⁻¹*Q=(Q:ℚ)/d := by ring
  have hf := Rat.floor_intCast_div_natCast (Q:ℤ) d
  have hc := Rat.ceil_intCast_div_natCast (Q:ℤ) d
  simp only [Int.cast_natCast] at hf hc
  cases s <;> simp only [box,rational,if_true,Bool.false_eq_true,if_false,abs_neg,abs_of_nonneg h,
    Box.round,neg_mul,Int.floor_neg,Int.ceil_neg,he,hf,hc]
def atom (n : ℕ) := box (datum (n+1) n)
theorem atom_eq (n : ℕ) : atom n=rowMass n := by
  rw [atom,box_eq,rational_eq]
  rfl
end OddMobius.Weighted.Reciprocal

namespace OddMobius.Weighted.Reciprocal

def advance : ℕ → ℕ → MassBox → MassBox × Bool
  | 0,_,m => (m,true)
  | n+1,k,m =>
    let m' := m.plus (atom (k+1))
    let tail := advance n (k+1) m'
    (tail.1,between m' && tail.2)

theorem advance_eq (n k : ℕ) (m : MassBox) : advance n k m = curve n k m := by
  induction n generalizing k m with
  | zero => rfl
  | succ n ih => simp only [advance,curve,atom_eq,ih]

def eulerStep (p : ℕ) (u : ℤ) :=
  if (2 ≤ p ∧ Factors.first p=p) ∧ p≠2 then u-(-u/((p-1)^2:ℕ)) else u

theorem eulerStep_eq (p : ℕ) (u : ℤ) : eulerStep p u=prodFastStep p u := by
  simp only [eulerStep,prodFastStep,Factors.first_eq]
  split
  next h =>
    have hp : 1 ≤ p := by omega
    have hj := Rat.ceil_intCast_div_natCast u ((p-1)^2)
    rw [Nat.cast_pow,Nat.cast_sub hp,Nat.cast_one] at hj
    rw [hj,sub_eq_add_neg]
  next => rfl

def product : ℕ → ℕ → ℤ → ℤ
  | 0,_,u => u
  | n+1,k,u => product n (k+1) (eulerStep (k+1) u)
theorem product_eq (n k : ℕ) (u : ℤ) : product n k u=prodFast n k u := by
  induction n generalizing k u with
  | zero => rfl
  | succ n ih => simp only [product,prodFast,ih,eulerStep_eq]
end OddMobius.Weighted.Reciprocal

namespace OddMobius.Weighted
def massState : ℕ → MassBox
  | 0 => ⟨⟨725736417528,725736421623⟩,1553100652503⟩
  | 1 => ⟨⟨725801605232,725801610351⟩,1553220338025⟩
  | 2 => ⟨⟨725829874760,725829880903⟩,1553299005850⟩
  | 3 => ⟨⟨725836880619,725836887786⟩,1553343720632⟩
  | 4 => ⟨⟨725821775705,725821783896⟩,1553406136071⟩
  | 5 => ⟨⟨725827615974,725827625189⟩,1553453533715⟩
  | 6 => ⟨⟨725800605094,725800615333⟩,1553501033342⟩
  | 7 => ⟨⟨725807700720,725807711983⟩,1553523958824⟩
  | 8 => ⟨⟨725811009212,725811021499⟩,1553544142244⟩
  | 9 => ⟨⟨725810593352,725810606663⟩,1553556896416⟩
  | 10 => ⟨⟨725816661530,725816675865⟩,1553578177619⟩
  | 11 => ⟨⟨725824281334,725824296693⟩,1553594697847⟩
  | 12 => ⟨⟨725824708278,725824724661⟩,1553601888158⟩
  | 13 => ⟨⟨725830602525,725830619932⟩,1553615147207⟩
  | 14 => ⟨⟨725835123637,725835142068⟩,1553625514858⟩
  | 15 => ⟨⟨725836179647,725836199102⟩,1553632221039⟩
  | 16 => ⟨⟨725835569849,725835590328⟩,1553637814523⟩
  | 17 => ⟨⟨725838794697,725838816200⟩,1553645699471⟩
  | 18 => ⟨⟨725840800254,725840822781⟩,1553651426819⟩
  | 19 => ⟨⟨725845842061,725845865612⟩,1553661117154⟩
  | 20 => ⟨⟨725845760660,725845785235⟩,1553664740474⟩
  | 21 => ⟨⟨725850240899,725850266498⟩,1553672974075⟩
  | 22 => ⟨⟨725850106295,725850132918⟩,1553676231240⟩
  | 23 => ⟨⟨725852581552,725852609199⟩,1553681999267⟩
  | 24 => ⟨⟨725852581585,725852610256⟩,1553684316980⟩
  | 25 => ⟨⟨725844281893,725844311588⟩,1553696925070⟩
  | 26 => ⟨⟨725844983883,725845014602⟩,1553700330085⟩
  | 27 => ⟨⟨725844865804,725844897547⟩,1553703385540⟩
  | 28 => ⟨⟨725846739289,725846772056⟩,1553706868032⟩
  | 29 => ⟨⟨725846211970,725846245761⟩,1553709155520⟩
  | 30 => ⟨⟨725845983987,725846018802⟩,1553711936156⟩
  | 31 => ⟨⟨725846267933,725846303772⟩,1553714133372⟩
  | 32 => ⟨⟨725847195487,725847232350⟩,1553717257342⟩
  | 33 => ⟨⟨725847388906,725847426793⟩,1553719081529⟩
  | 34 => ⟨⟨725846563581,725846602492⟩,1553720951837⟩
  | 35 => ⟨⟨725842737316,725842777251⟩,1553726322334⟩
  | 36 => ⟨⟨725842633225,725842674184⟩,1553727828024⟩
  | 37 => ⟨⟨725842767623,725842809606⟩,1553730847764⟩
  | 38 => ⟨⟨725846205012,725846248019⟩,1553735053125⟩
  | 39 => ⟨⟨725846429740,725846473771⟩,1553736303574⟩
  | 40 => ⟨⟨725847583408,725847628463⟩,1553738275658⟩
  | 41 => ⟨⟨725848956923,725849003002⟩,1553740914048⟩
  | 42 => ⟨⟨725849190566,725849237669⟩,1553742024291⟩
  | 43 => ⟨⟨725848971364,725849019491⟩,1553743081820⟩
  | 44 => ⟨⟨725848976523,725849025674⟩,1553743936578⟩
  | 45 => ⟨⟨725849945767,725849995942⟩,1553746581459⟩
  | 46 => ⟨⟨725849871849,725849923048⟩,1553747468170⟩
  | 47 => ⟨⟨725849669142,725849721365⟩,1553749037635⟩
  | 48 => ⟨⟨725849761074,725849814321⟩,1553749988894⟩
  | 49 => ⟨⟨725850977749,725851032020⟩,1553752388146⟩
  | 50 => ⟨⟨725851632557,725851687852⟩,1553753591016⟩
  | 51 => ⟨⟨725851963529,725852019848⟩,1553754727229⟩
  | 52 => ⟨⟨725851804557,725851861900⟩,1553755502904⟩
  | 53 => ⟨⟨725851935587,725851993954⟩,1553756314676⟩
  | 54 => ⟨⟨725850061048,725850120439⟩,1553758564662⟩
  | 55 => ⟨⟨725849901404,725849961819⟩,1553759334872⟩
  | 56 => ⟨⟨725850003588,725850065027⟩,1553760223114⟩
  | 57 => ⟨⟨725850524578,725850587041⟩,1553761447205⟩
  | 58 => ⟨⟨725850448221,725850511708⟩,1553761952076⟩
  | 59 => ⟨⟨725850223368,725850287879⟩,1553762962094⟩
  | 60 => ⟨⟨725849634248,725849699783⟩,1553764054031⟩
  | _ => ⟨⟨0,0⟩,0⟩
def prodState : ℕ → ℤ
  | 0 => 1553821758398
  | 1 => 1553825952655
  | 2 => 1553828609252
  | 3 => 1553830489754
  | 4 => 1553831942609
  | 5 => 1553833020366
  | 6 => 1553833848786
  | 7 => 1553834538995
  | 8 => 1553835123661
  | 9 => 1553835581618
  | 10 => 1553836000837
  | 11 => 1553836336174
  | 12 => 1553836641842
  | 13 => 1553836920093
  | 14 => 1553837152349
  | 15 => 1553837358447
  | 16 => 1553837543973
  | 17 => 1553837726575
  | 18 => 1553837873213
  | 19 => 1553838005139
  | 20 => 1553838134808
  | 21 => 1553838251132
  | 22 => 1553838361297
  | 23 => 1553838458491
  | 24 => 1553838555543
  | 25 => 1553838641845
  | 26 => 1553838716970
  | 27 => 1553838790394
  | 28 => 1553838857391
  | 29 => 1553838924834
  | 30 => 1553838981744
  | 31 => 1553839040656
  | 32 => 1553839095452
  | 33 => 1553839146689
  | 34 => 1553839195199
  | 35 => 1553839238995
  | 36 => 1553839283019
  | 37 => 1553839323369
  | 38 => 1553839361341
  | 39 => 1553839399380
  | 40 => 1553839434448
  | 41 => 1553839466729
  | 42 => 1553839500504
  | 43 => 1553839532130
  | 44 => 1553839559821
  | 45 => 1553839588122
  | 46 => 1553839616481
  | 47 => 1553839640673
  | 48 => 1553839665914
  | 49 => 1553839689250
  | 50 => 1553839711996
  | 51 => 1553839733914
  | 52 => 1553839754694
  | 53 => 1553839775092
  | 54 => 1553839794797
  | 55 => 1553839813822
  | 56 => 1553839833082
  | 57 => 1553839850873
  | 58 => 1553839867711
  | 59 => 1553839884772
  | 60 => 1553839900663
  | _ => 0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedMassBlockGroup0 :
    (curve 2048 8192 (massState 0) = (massState 1,true) ∧ prodFast 2048 8192 (prodState 0)=prodState 1) ∧
    (curve 2048 10240 (massState 1) = (massState 2,true) ∧ prodFast 2048 10240 (prodState 1)=prodState 2) ∧
    (curve 2048 12288 (massState 2) = (massState 3,true) ∧ prodFast 2048 12288 (prodState 2)=prodState 3) ∧
    (curve 2048 14336 (massState 3) = (massState 4,true) ∧ prodFast 2048 14336 (prodState 3)=prodState 4) ∧
    (curve 2048 16384 (massState 4) = (massState 5,true) ∧ prodFast 2048 16384 (prodState 4)=prodState 5) ∧
    (curve 2048 18432 (massState 5) = (massState 6,true) ∧ prodFast 2048 18432 (prodState 5)=prodState 6) ∧
    (curve 2048 20480 (massState 6) = (massState 7,true) ∧ prodFast 2048 20480 (prodState 6)=prodState 7) ∧
    (curve 2048 22528 (massState 7) = (massState 8,true) ∧ prodFast 2048 22528 (prodState 7)=prodState 8) ∧
    (curve 2048 24576 (massState 8) = (massState 9,true) ∧ prodFast 2048 24576 (prodState 8)=prodState 9) ∧
    (curve 2048 26624 (massState 9) = (massState 10,true) ∧ prodFast 2048 26624 (prodState 9)=prodState 10) ∧
    (curve 2048 28672 (massState 10) = (massState 11,true) ∧ prodFast 2048 28672 (prodState 10)=prodState 11) ∧
    (curve 2048 30720 (massState 11) = (massState 12,true) ∧ prodFast 2048 30720 (prodState 11)=prodState 12) := by
  exact ⟨(by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedMassBlockGroup1 :
    (curve 2048 32768 (massState 12) = (massState 13,true) ∧ prodFast 2048 32768 (prodState 12)=prodState 13) ∧
    (curve 2048 34816 (massState 13) = (massState 14,true) ∧ prodFast 2048 34816 (prodState 13)=prodState 14) ∧
    (curve 2048 36864 (massState 14) = (massState 15,true) ∧ prodFast 2048 36864 (prodState 14)=prodState 15) ∧
    (curve 2048 38912 (massState 15) = (massState 16,true) ∧ prodFast 2048 38912 (prodState 15)=prodState 16) ∧
    (curve 2048 40960 (massState 16) = (massState 17,true) ∧ prodFast 2048 40960 (prodState 16)=prodState 17) ∧
    (curve 2048 43008 (massState 17) = (massState 18,true) ∧ prodFast 2048 43008 (prodState 17)=prodState 18) ∧
    (curve 2048 45056 (massState 18) = (massState 19,true) ∧ prodFast 2048 45056 (prodState 18)=prodState 19) ∧
    (curve 2048 47104 (massState 19) = (massState 20,true) ∧ prodFast 2048 47104 (prodState 19)=prodState 20) ∧
    (curve 2048 49152 (massState 20) = (massState 21,true) ∧ prodFast 2048 49152 (prodState 20)=prodState 21) ∧
    (curve 2048 51200 (massState 21) = (massState 22,true) ∧ prodFast 2048 51200 (prodState 21)=prodState 22) ∧
    (curve 2048 53248 (massState 22) = (massState 23,true) ∧ prodFast 2048 53248 (prodState 22)=prodState 23) ∧
    (curve 2048 55296 (massState 23) = (massState 24,true) ∧ prodFast 2048 55296 (prodState 23)=prodState 24) := by
  exact ⟨(by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedMassBlockGroup2 :
    (curve 2048 57344 (massState 24) = (massState 25,true) ∧ prodFast 2048 57344 (prodState 24)=prodState 25) ∧
    (curve 2048 59392 (massState 25) = (massState 26,true) ∧ prodFast 2048 59392 (prodState 25)=prodState 26) ∧
    (curve 2048 61440 (massState 26) = (massState 27,true) ∧ prodFast 2048 61440 (prodState 26)=prodState 27) ∧
    (curve 2048 63488 (massState 27) = (massState 28,true) ∧ prodFast 2048 63488 (prodState 27)=prodState 28) ∧
    (curve 2048 65536 (massState 28) = (massState 29,true) ∧ prodFast 2048 65536 (prodState 28)=prodState 29) ∧
    (curve 2048 67584 (massState 29) = (massState 30,true) ∧ prodFast 2048 67584 (prodState 29)=prodState 30) ∧
    (curve 2048 69632 (massState 30) = (massState 31,true) ∧ prodFast 2048 69632 (prodState 30)=prodState 31) ∧
    (curve 2048 71680 (massState 31) = (massState 32,true) ∧ prodFast 2048 71680 (prodState 31)=prodState 32) ∧
    (curve 2048 73728 (massState 32) = (massState 33,true) ∧ prodFast 2048 73728 (prodState 32)=prodState 33) ∧
    (curve 2048 75776 (massState 33) = (massState 34,true) ∧ prodFast 2048 75776 (prodState 33)=prodState 34) ∧
    (curve 2048 77824 (massState 34) = (massState 35,true) ∧ prodFast 2048 77824 (prodState 34)=prodState 35) ∧
    (curve 2048 79872 (massState 35) = (massState 36,true) ∧ prodFast 2048 79872 (prodState 35)=prodState 36) := by
  exact ⟨(by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedMassBlockGroup3 :
    (curve 2048 81920 (massState 36) = (massState 37,true) ∧ prodFast 2048 81920 (prodState 36)=prodState 37) ∧
    (curve 2048 83968 (massState 37) = (massState 38,true) ∧ prodFast 2048 83968 (prodState 37)=prodState 38) ∧
    (curve 2048 86016 (massState 38) = (massState 39,true) ∧ prodFast 2048 86016 (prodState 38)=prodState 39) ∧
    (curve 2048 88064 (massState 39) = (massState 40,true) ∧ prodFast 2048 88064 (prodState 39)=prodState 40) ∧
    (curve 2048 90112 (massState 40) = (massState 41,true) ∧ prodFast 2048 90112 (prodState 40)=prodState 41) ∧
    (curve 2048 92160 (massState 41) = (massState 42,true) ∧ prodFast 2048 92160 (prodState 41)=prodState 42) ∧
    (curve 2048 94208 (massState 42) = (massState 43,true) ∧ prodFast 2048 94208 (prodState 42)=prodState 43) ∧
    (curve 2048 96256 (massState 43) = (massState 44,true) ∧ prodFast 2048 96256 (prodState 43)=prodState 44) ∧
    (curve 2048 98304 (massState 44) = (massState 45,true) ∧ prodFast 2048 98304 (prodState 44)=prodState 45) ∧
    (curve 2048 100352 (massState 45) = (massState 46,true) ∧ prodFast 2048 100352 (prodState 45)=prodState 46) ∧
    (curve 2048 102400 (massState 46) = (massState 47,true) ∧ prodFast 2048 102400 (prodState 46)=prodState 47) ∧
    (curve 2048 104448 (massState 47) = (massState 48,true) ∧ prodFast 2048 104448 (prodState 47)=prodState 48) := by
  exact ⟨(by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedMassBlockGroup4 :
    (curve 2048 106496 (massState 48) = (massState 49,true) ∧ prodFast 2048 106496 (prodState 48)=prodState 49) ∧
    (curve 2048 108544 (massState 49) = (massState 50,true) ∧ prodFast 2048 108544 (prodState 49)=prodState 50) ∧
    (curve 2048 110592 (massState 50) = (massState 51,true) ∧ prodFast 2048 110592 (prodState 50)=prodState 51) ∧
    (curve 2048 112640 (massState 51) = (massState 52,true) ∧ prodFast 2048 112640 (prodState 51)=prodState 52) ∧
    (curve 2048 114688 (massState 52) = (massState 53,true) ∧ prodFast 2048 114688 (prodState 52)=prodState 53) ∧
    (curve 2048 116736 (massState 53) = (massState 54,true) ∧ prodFast 2048 116736 (prodState 53)=prodState 54) ∧
    (curve 2048 118784 (massState 54) = (massState 55,true) ∧ prodFast 2048 118784 (prodState 54)=prodState 55) ∧
    (curve 2048 120832 (massState 55) = (massState 56,true) ∧ prodFast 2048 120832 (prodState 55)=prodState 56) ∧
    (curve 2048 122880 (massState 56) = (massState 57,true) ∧ prodFast 2048 122880 (prodState 56)=prodState 57) ∧
    (curve 2048 124928 (massState 57) = (massState 58,true) ∧ prodFast 2048 124928 (prodState 57)=prodState 58) ∧
    (curve 2048 126976 (massState 58) = (massState 59,true) ∧ prodFast 2048 126976 (prodState 58)=prodState 59) ∧
    (curve 2048 129024 (massState 59) = (massState 60,true) ∧ prodFast 2048 129024 (prodState 59)=prodState 60) := by
  exact ⟨(by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel),
    (by rw [←Reciprocal.advance_eq,←Reciprocal.product_eq]; decide +kernel)⟩
theorem massBlocks (i : Fin 60) : curve 2048 (8192+2048*i.val) (massState i.val)=(massState (i.val+1),true) ∧ prodFast 2048 (8192+2048*i.val) (prodState i.val)=prodState (i.val+1) := by
  fin_cases i
  · exact checkedMassBlockGroup0.1
  · exact checkedMassBlockGroup0.2.1
  · exact checkedMassBlockGroup0.2.2.1
  · exact checkedMassBlockGroup0.2.2.2.1
  · exact checkedMassBlockGroup0.2.2.2.2.1
  · exact checkedMassBlockGroup0.2.2.2.2.2.1
  · exact checkedMassBlockGroup0.2.2.2.2.2.2.1
  · exact checkedMassBlockGroup0.2.2.2.2.2.2.2.1
  · exact checkedMassBlockGroup0.2.2.2.2.2.2.2.2.1
  · exact checkedMassBlockGroup0.2.2.2.2.2.2.2.2.2.1
  · exact checkedMassBlockGroup0.2.2.2.2.2.2.2.2.2.2.1
  · exact checkedMassBlockGroup0.2.2.2.2.2.2.2.2.2.2.2
  · exact checkedMassBlockGroup1.1
  · exact checkedMassBlockGroup1.2.1
  · exact checkedMassBlockGroup1.2.2.1
  · exact checkedMassBlockGroup1.2.2.2.1
  · exact checkedMassBlockGroup1.2.2.2.2.1
  · exact checkedMassBlockGroup1.2.2.2.2.2.1
  · exact checkedMassBlockGroup1.2.2.2.2.2.2.1
  · exact checkedMassBlockGroup1.2.2.2.2.2.2.2.1
  · exact checkedMassBlockGroup1.2.2.2.2.2.2.2.2.1
  · exact checkedMassBlockGroup1.2.2.2.2.2.2.2.2.2.1
  · exact checkedMassBlockGroup1.2.2.2.2.2.2.2.2.2.2.1
  · exact checkedMassBlockGroup1.2.2.2.2.2.2.2.2.2.2.2
  · exact checkedMassBlockGroup2.1
  · exact checkedMassBlockGroup2.2.1
  · exact checkedMassBlockGroup2.2.2.1
  · exact checkedMassBlockGroup2.2.2.2.1
  · exact checkedMassBlockGroup2.2.2.2.2.1
  · exact checkedMassBlockGroup2.2.2.2.2.2.1
  · exact checkedMassBlockGroup2.2.2.2.2.2.2.1
  · exact checkedMassBlockGroup2.2.2.2.2.2.2.2.1
  · exact checkedMassBlockGroup2.2.2.2.2.2.2.2.2.1
  · exact checkedMassBlockGroup2.2.2.2.2.2.2.2.2.2.1
  · exact checkedMassBlockGroup2.2.2.2.2.2.2.2.2.2.2.1
  · exact checkedMassBlockGroup2.2.2.2.2.2.2.2.2.2.2.2
  · exact checkedMassBlockGroup3.1
  · exact checkedMassBlockGroup3.2.1
  · exact checkedMassBlockGroup3.2.2.1
  · exact checkedMassBlockGroup3.2.2.2.1
  · exact checkedMassBlockGroup3.2.2.2.2.1
  · exact checkedMassBlockGroup3.2.2.2.2.2.1
  · exact checkedMassBlockGroup3.2.2.2.2.2.2.1
  · exact checkedMassBlockGroup3.2.2.2.2.2.2.2.1
  · exact checkedMassBlockGroup3.2.2.2.2.2.2.2.2.1
  · exact checkedMassBlockGroup3.2.2.2.2.2.2.2.2.2.1
  · exact checkedMassBlockGroup3.2.2.2.2.2.2.2.2.2.2.1
  · exact checkedMassBlockGroup3.2.2.2.2.2.2.2.2.2.2.2
  · exact checkedMassBlockGroup4.1
  · exact checkedMassBlockGroup4.2.1
  · exact checkedMassBlockGroup4.2.2.1
  · exact checkedMassBlockGroup4.2.2.2.1
  · exact checkedMassBlockGroup4.2.2.2.2.1
  · exact checkedMassBlockGroup4.2.2.2.2.2.1
  · exact checkedMassBlockGroup4.2.2.2.2.2.2.1
  · exact checkedMassBlockGroup4.2.2.2.2.2.2.2.1
  · exact checkedMassBlockGroup4.2.2.2.2.2.2.2.2.1
  · exact checkedMassBlockGroup4.2.2.2.2.2.2.2.2.2.1
  · exact checkedMassBlockGroup4.2.2.2.2.2.2.2.2.2.2.1
  · exact checkedMassBlockGroup4.2.2.2.2.2.2.2.2.2.2.2
def capAt (i : ℕ) : Prop := (massState i).Fits (partialSum h (8192+2048*i)) (absPartial (8192+2048*i)) ∧
  finiteProduct (8192+2048*i)*Q ≤ (prodState i:ℝ)
theorem statesFit (i : ℕ) (hi : i≤60) : capAt i := by
  induction i with
  | zero => exact ⟨mass8192,cap8192⟩
  | succ i ih =>
    obtain ⟨hm,hp⟩ := ih (by omega)
    obtain ⟨m,p⟩ := massBlocks ⟨i,by omega⟩
    change curve 2048 (8192+2048*i) (massState i)=(massState (i+1),true) at m
    change prodFast 2048 (8192+2048*i) (prodState i)=prodState (i+1) at p
    have m' := congrArg Prod.fst m
    change (curve 2048 (8192+2048*i) (massState i)).1=massState (i+1) at m'
    rw [curve_eq] at m'
    have m1 := massWalk_fits 2048 _ _ hm
    rw [m'] at m1
    have p1 := prodWalk_upper 2048 _ _ hp
    rw [← prodFast_eq,p] at p1
    unfold capAt
    rw [show 8192+2048*(i+1)=8192+2048*i+2048 by omega]
    exact ⟨m1,p1⟩
theorem tight_mass {x : ℕ} (hx : 8192≤x) :
    660045/1000000 ≤ partialSum h x ∧ partialSum h x ≤ 660245/1000000 := by
  rcases le_or_gt 131072 x with big|near
  · obtain ⟨⟨⟨hl,hu⟩,ha⟩,hp⟩ := statesFit 60 (by decide)
    change (725849634248:ℝ) ≤ partialSum h 131072*Q at hl
    change partialSum h 131072*Q ≤ (725849699783:ℝ) at hu
    change (1553764054031:ℝ) ≤ absPartial 131072*Q at ha
    change finiteProduct 131072*Q ≤ (1553839900663:ℝ) at hp
    have err := abs_le.mp (anchored (P:=131072) (by decide) big)
    unfold absPartial at ha
    norm_num [Q] at hl hu hp ha err ⊢
    constructor <;> linarith [err.1,err.2]
  · rcases hx.eq_or_lt with rfl|lt
    · obtain ⟨⟨hl,hu⟩,_⟩ := mass8192
      norm_num [Q] at hl hu ⊢
      constructor <;> linarith
    · let i := (x-8193)/2048
      have idx : i<60 := by dsimp [i];omega
      have m := (massBlocks ⟨i,idx⟩).1
      change curve 2048 (8192+2048*i) (massState i)=(massState (i+1),true) at m
      have hh := curve_bounds 2048 _ _ (statesFit i idx.le).1
      rw [m] at hh
      exact hh rfl x (by dsimp [i];omega) (by dsimp [i];omega)
end OddMobius.Weighted

namespace OddMobius.Weighted.Sieve
open Finset

def error (k : ℕ) : ℕ := (rank true k - rank false k) + (rank false k - rank true k) + k

theorem inverse_bounds {k : ℕ} (h : ∀ i < k, progression i=true) :
    |∑ n ∈ Icc 1 k, inverseWeight n| * scale ≤ (error k:ℝ) := by
  have hp := mass_bounds true (Nat.zero_le k) (fun i _ hi => h i hi)
  have hn := mass_bounds false (Nat.zero_le k) (fun i _ hi => h i hi)
  have p0 : rank true 0=0 := by decide +kernel
  have n0 : rank false 0=0 := by decide +kernel
  simp only [p0,n0,Nat.cast_zero,sub_zero] at hp hn
  have eq : Icc 1 k = Ioc 0 k := by ext n;simp [Nat.succ_le_iff]
  rw [eq]
  have f : (∑ n ∈ Ioc 0 k, inverseWeight n) = (∑ n ∈ Ioc 0 k,weight true n) - ∑ n ∈ Ioc 0 k,weight false n := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    exact fun n hn => split_weight n (mem_Ioc.mp hn).1
  rw [f,← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) scale),← abs_mul,sub_mul,abs_le]
  unfold error
  rcases le_total (rank true k) (rank false k) with hpn|hnp
  · simp only [Nat.sub_eq_zero_of_le hpn,zero_add,Nat.cast_add,Nat.cast_sub hpn]
    have hs : (rank true k:ℝ)≤rank false k := by exact_mod_cast hpn
    constructor <;> linarith only [hp.1,hp.2,hn.1,hn.2,hs]
  · simp only [Nat.sub_eq_zero_of_le hnp,add_zero,Nat.cast_add,Nat.cast_sub hnp]
    have hs : (rank false k:ℝ)≤rank true k := by exact_mod_cast hnp
    constructor <;> linarith only [hp.1,hp.2,hn.1,hn.2,hs]

def envelopeBlock (bound : ℕ) : ℕ → ℕ → Bool
  | 0,_ => true
  | n+1,i => decide (error i * 10000000 ≤ bound * scale) && envelopeBlock bound n (i+1)

theorem envelope_spec {bound lo n i : ℕ} (h : envelopeBlock bound n lo = true)
    (hl : lo ≤ i) (hu : i < lo+n) : error i * 10000000 ≤ bound * scale := by
  induction n generalizing lo with
  | zero => omega
  | succ n ih =>
    simp only [envelopeBlock,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases hl.eq_or_lt with he|he
    · simpa [he] using h.1
    · exact ih h.2 (by omega) (by omega)

end OddMobius.Weighted.Sieve

namespace OddMobius.Weighted.Sieve.Witness
open Finset
def invLimit : ℕ → ℕ
  | 0 => 10000002
  | 1 => 10000002
  | 2 => 10000002
  | 3 => 6666670
  | 4 => 3238102
  | 5 => 2226451
  | 6 => 1074657
  | 7 => 600243
  | 8 => 337044
  | 9 => 216408
  | 10 => 157363
  | 11 => 117778
  | 12 => 62082
  | 13 => 39295
  | 14 => 35821
  | 15 => 48699
  | 16 => 78193
  | _ => 0
def ends : ℕ → List ℕ
  | 0 => [2]
  | 1 => [2,4]
  | 2 => [2,4,8]
  | 3 => [4,6,9,16]
  | 4 => [10,13,19,32]
  | 5 => [16,18,21,27,39,64]
  | 6 => [37,43,55,67,79,104,128]
  | 7 => [66,69,75,81,87,90,93,96,99,111,135,147,159,184,208,256]
  | 8 => [130,133,139,145,148,151,157,163,175,199,211,223,235,247,271,295,319,368,392,416,464,512]
  | 9 => [261,264,267,279,291,303,315,327,333,336,339,342,344,345,351,375,399,423,447,471,495,519,543,567,579,591,615,639,688,736,784,832,880,928,976,1024]
  | 10 => [535,541,547,553,554,555,556,559,571,583,589,595,607,631,655,679,703,727,751,775,799,847,871,895,943,991,1039,1087,1135,1183,1231,1279,1328,1376,1424,1472,1520,1568,1664,1760,1856,1952,2048]
  | 11 => [1071,1119,1167,1191,1215,1239,1263,1311,1359,1383,1395,1401,1407,1413,1416,1418,1419,1431,1455,1503,1551,1599,1647,1695,1743,1791,1887,1935,1983,2031,2079,2127,2175,2271,2367,2463,2559,2656,2752,2848,2944,3040,3136,3232,3328,3424,3520,3616,3712,3904,4096]
  | 12 => [2059,2071,2095,2143,2191,2215,2239,2263,2287,2311,2335,2359,2383,2431,2479,2527,2551,2575,2599,2623,2647,2671,2719,2767,2815,2863,2911,2935,2959,3007,3055,3103,3127,3151,3175,3199,3223,3247,3271,3283,3289,3295,3296,3297,3298,3301,3307,3319,3343,3367,3391,3415,3439,3463,3487,3535,3583,3631,3679,3775,3823,3871,3967,4063,4159,4207,4255,4303,4351,4447,4543,4639,4735,4831,4927,5023,5119,5216,5312,5408,5504,5600,5696,5792,5888,5984,6080,6176,6272,6368,6464,6560,6656,6752,6848,6944,7040,7136,7232,7328,7424,7520,7616,7808,8000,8096,8192]
  | 13 => [4119,4143,4191,4239,4263,4275,4287,4335,4383,4431,4479,4527,4575,4623,4671,4719,4767,4815,4839,4863,4869,4875,4881,4887,4890,4893,4896,4899,4911,4923,4935,4959,5007,5055,5103,5151,5175,5199,5247,5271,5295,5319,5343,5355,5367,5373,5379,5385,5391,5403,5415,5439,5487,5535,5583,5631,5679,5727,5823,5871,5919,5967,6015,6111,6159,6207,6303,6351,6399,6447,6495,6591,6687,6783,6879,6927,6975,7023,7071,7119,7167,7263,7359,7407,7431,7455,7479,7503,7551,7647,7743,7839,7935,8031,8127,8175,8223,8271,8319,8367,8415,8463,8487,8511,8535,8559,8583,8607,8631,8655,8703,8751,8799,8847,8895,8991,9087,9183,9279,9375,9471,9567,9663,9759,9807,9855,9879,9903,9927,9951,9999,10047,10143,10239,10288,10336,10384,10432,10528,10624,10720,10816,10912,11008,11104,11200,11296,11392,11488,11584,11632,11680,11728,11776,11824,11872,11920,11968,12016,12064,12112,12160,12208,12256,12304,12352,12448,12544,12640,12736,12928,13024,13120,13216,13312,13408,13504,13696,13888,14080,14176,14272,14368,14464,14560,14656,14752,14848,14944,15040,15136,15232,15424,15520,15616,15712,15808,15904,16000,16096,16192,16288,16384]
  | 14 => [8239,8287,8335,8383,8407,8431,8455,8479,8503,8515,8527,8539,8551,8563,8575,8587,8599,8611,8623,8635,8647,8659,8662,8665,8671,8695,8719,8743,8767,8815,8863,8911,8959,9007,9055,9103,9151,9247,9343,9439,9535,9583,9631,9679,9727,9775,9823,9847,9871,9895,9907,9919,9925,9931,9937,9943,9967,10015,10063,10111,10159,10207,10255,10303,10351,10399,10447,10495,10591,10687,10783,10879,10975,11071,11167,11263,11359,11455,11551,11599,11647,11695,11743,11767,11779,11791,11815,11839,11887,11935,11983,12031,12079,12127,12175,12223,12271,12319,12367,12415,12511,12607,12703,12799,12895,12991,13087,13183,13279,13375,13471,13567,13663,13759,13855,13951,14047,14143,14239,14335,14431,14479,14527,14575,14623,14719,14815,14911,15007,15103,15199,15295,15391,15487,15583,15679,15727,15775,15823,15871,15967,16063,16159,16207,16255,16351,16447,16543,16639,16831,17023,17215,17407,17599,17791,17983,18175,18271,18367,18463,18559,18655,18751,18847,18943,19039,19087,19135,19183,19231,19279,19327,19375,19423,19519,19615,19711,19807,19903,19999,20095,20191,20287,20383,20479,20576,20672,20768,20864,20912,20960,21008,21056,21104,21152,21248,21344,21440,21536,21632,21824,22016,22208,22304,22400,22592,22784,22976,23168,23264,23360,23552,23744,23840,23936,24032,24080,24128,24176,24224,24248,24272,24320,24416,24512,24608,24704,24896,25088,25280,25472,25664,25856,26048,26240,26432,26624,26816,27008,27200,27392,27584,27776,27968,28160,28352,28448,28544,28736,28928,29120,29312,29504,29600,29696,29792,29888,29984,30080,30176,30272,30368,30464,30560,30656,30752,30848,30944,31040,31088,31136,31232,31328,31424,31520,31616,31712,31808,31856,31904,31928,31952,31964,31976,31982,31988,31994,32000,32002,32003,32006,32012,32024,32048,32096,32144,32192,32240,32288,32384,32480,32576,32768]
  | 15 => [16575,16767,16959,17151,17343,17535,17727,17919,18111,18303,18495,18687,18879,19071,19263,19455,19647,19839,20031,20223,20415,20607,20799,20991,21183,21375,21567,21759,21951,22143,22335,22527,22719,22911,23103,23295,23487,23679,23871,24063,24255,24447,24639,24831,25215,25599,25791,25983,26367,26751,26943,27135,27519,27903,28287,28671,29055,29439,29631,29823,30015,30207,30399,30591,30783,30975,31167,31359,31551,31743,31935,32127,32319,32511,32895,33279,33663,33855,34047,34431,34815,35199,35583,35967,36351,36735,36927,37119,37311,37503,37887,38271,38655,39039,39423,39807,40191,40575,40959,41344,41728,42112,42304,42496,42688,42880,43072,43264,43456,43648,43840,44032,44416,44800,45184,45568,45952,46336,46528,46720,46912,47104,47296,47488,47680,47872,48064,48256,48448,48640,48832,49024,49216,49408,49600,49792,49984,50176,50560,50944,51136,51328,51520,51712,52096,52480,52672,52864,53056,53248,53632,54016,54208,54400,54592,54784,54976,55168,55360,55552,55744,55936,56128,56320,56704,56896,57088,57280,57376,57472,57568,57664,57760,57856,57952,58048,58144,58240,58288,58336,58432,58528,58624,58720,58816,58912,59008,59056,59104,59152,59200,59248,59296,59344,59392,59440,59488,59512,59536,59560,59566,59568,59569,59572,59578,59584,59608,59632,59656,59680,59704,59728,59752,59776,59800,59824,59848,59872,59920,59968,60064,60112,60160,60208,60256,60352,60448,60544,60640,60736,60832,60928,61024,61120,61312,61504,61696,61888,62080,62272,62464,62656,62848,63040,63232,63424,63616,63808,64000,64192,64384,64576,64768,64960,65152,65344,65536]
  | 16 => [33464,34162,34860,35557,36255,36953,37651,38348,39046,39744,40442,41139,41837,42534,43232,43929,44627,45325,46023,46720,47418,48116,48814,49511,50209,50907,51605,52302,53000,53697,54395,55092,55790,56488,57186,57883,58581,59279,59977,60674,61372,62070,62768,63465,64163,64860,65558,66255,66953,67651,68349,69046,69744,70442,71140,71837,72535,73233,73931,74628,75326,76023,76721,77418,78116,78814,79512,80209,80907,81605,82303,83000,83698,84396,85094,85791,86489,87186,87884,88581,89279,89977,90675,91372,92070,92768,93466,94163,94861,95559,95908,96257,96606,96954,97652,98349,99047,99744,100442,101140,101838,102535,103233,103931,104629,105326,106024,106722,107071,107420,107769,108117,108466,108815,109164,109512,109861,110210,110559,110907,111256,111605,111954,112303,112652,113001,113176,113350,113698,113873,114047,114222,114396,114745,114920,115094,115269,115443,115618,115792,116141,116489,116664,116838,117013,117187,117362,117536,117711,117885,118060,118234,118409,118583,118758,118932,119106,119280,119455,119542,119629,119717,119804,119891,119978,120066,120153,120240,120327,120414,120458,120501,120523,120534,120540,120543,120545,120548,120551,120556,120562,120567,120568,120569,120570,120573,120578,120588,120610,120632,120675,120719,120763,120807,120850,120937,121024,121199,121373,121548,121722,121896,122070]
  | _ => []

def spread (a b : ℕ) := max (rank true b - rank false a) (rank false b - rank true a) + b

theorem rank_mono (s : Bool) {a b : ℕ} (h : a≤b) (ok : ∀ i < b, progression i=true) : rank s a ≤ rank s b := by
  induction b,h using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    apply (ih (fun i hi => ok i (by omega))).trans
    have hh := of_decide_eq_true (ok b (by omega))
    cases s with
    | false => change (counts b).2 ≤ (counts (b+1)).2; rw [congrArg Prod.snd hh]; exact Nat.le_add_right _ _
    | true => change (counts b).1 ≤ (counts (b+1)).1; rw [congrArg Prod.fst hh]; exact Nat.le_add_right _ _

theorem spread_ok {a b k : ℕ} (ha : a≤k) (hb : k≤b) (ok : ∀ i < b, progression i=true) : error k ≤ spread a b := by
  have ak (s : Bool) := rank_mono s ha (fun i hi => ok i (hi.trans_le hb))
  have kb (s : Bool) := rank_mono s hb ok
  unfold error spread
  have ap := ak true
  have an := ak false
  have bp := kb true
  have bn := kb false
  omega

def guard (c stop : ℕ) : List ℕ → ℕ → Bool
  | [],a => decide (stop < a)
  | b::bs,a => decide (a≤b ∧ b ≤ stop ∧ spread a b * 10000000 ≤ c*scale) && guard c stop bs (b+1)

theorem guard_sound (c stop : ℕ) (xs : List ℕ) (a k : ℕ) (lo : a≤k) (hi : k ≤ stop)
    (ok : ∀ i < stop, progression i=true) (h : guard c stop xs a=true) :
    error k*10000000 ≤ c*scale := by
  induction xs generalizing a with
  | nil => simp only [guard,decide_eq_true_eq] at h;omega
  | cons b bs ih =>
    simp only [guard,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases hkb : k≤b
    · exact (Nat.mul_le_mul_right _ (spread_ok lo hkb (fun i hi => ok i (hi.trans_le h.1.2.1)))).trans h.1.2.2
    · exact ih (b+1) (by omega) h.2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedSegmentGroup0 :
    (guard (invLimit 0) 2 (ends 0) 0=true) ∧
    (guard (invLimit 1) 4 (ends 1) 0=true) ∧
    (guard (invLimit 2) 8 (ends 2) 1=true) ∧
    (guard (invLimit 3) 16 (ends 3) 3=true) ∧
    (guard (invLimit 4) 32 (ends 4) 7=true) ∧
    (guard (invLimit 5) 64 (ends 5) 15=true) ∧
    (guard (invLimit 6) 128 (ends 6) 31=true) ∧
    (guard (invLimit 7) 256 (ends 7) 63=true) ∧
    (guard (invLimit 8) 512 (ends 8) 127=true) ∧
    (guard (invLimit 9) 1024 (ends 9) 255=true) ∧
    (guard (invLimit 10) 2048 (ends 10) 511=true) ∧
    (guard (invLimit 11) 4096 (ends 11) 1023=true) := by
  exact ⟨(by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedSegmentGroup1 :
    (guard (invLimit 12) 8192 (ends 12) 2047=true) ∧
    (guard (invLimit 13) 16384 (ends 13) 4095=true) ∧
    (guard (invLimit 14) 32768 (ends 14) 8191=true) ∧
    (guard (invLimit 15) 65536 (ends 15) 16383=true) ∧
    (guard (invLimit 16) 122070 (ends 16) 32767=true) := by
  exact ⟨(by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel)⟩

theorem all_segments (d : ℕ) (hd : d<17) : guard (invLimit d) (min 122070 (2^(d+1))) (ends d) (2^(d-1)-1)=true := by
  interval_cases d
  · exact checkedSegmentGroup0.1
  · exact checkedSegmentGroup0.2.1
  · exact checkedSegmentGroup0.2.2.1
  · exact checkedSegmentGroup0.2.2.2.1
  · exact checkedSegmentGroup0.2.2.2.2.1
  · exact checkedSegmentGroup0.2.2.2.2.2.1
  · exact checkedSegmentGroup0.2.2.2.2.2.2.1
  · exact checkedSegmentGroup0.2.2.2.2.2.2.2.1
  · exact checkedSegmentGroup0.2.2.2.2.2.2.2.2.1
  · exact checkedSegmentGroup0.2.2.2.2.2.2.2.2.2.1
  · exact checkedSegmentGroup0.2.2.2.2.2.2.2.2.2.2.1
  · exact checkedSegmentGroup0.2.2.2.2.2.2.2.2.2.2.2
  · exact checkedSegmentGroup1.1
  · exact checkedSegmentGroup1.2.1
  · exact checkedSegmentGroup1.2.2.1
  · exact checkedSegmentGroup1.2.2.2.1
  · exact checkedSegmentGroup1.2.2.2.2

theorem mass_envelope (d k : ℕ) (hd : d<17) (lo : 2^(d-1)-1≤k) (hi : k≤2^(d+1)) (cap : k≤122070)
    (ok : ∀ i < 122072, progression i=true) :
    |∑ n ∈ Icc 1 k, inverseWeight n| ≤ (invLimit d:ℝ)/10000000 := by
  have raw := guard_sound _ _ _ _ k lo (le_min cap hi) (fun i hi => ok i (by omega)) (all_segments d hd)
  have hh := inverse_bounds (k:=k) (fun i hi => ok i (by omega))
  have he : (error k:ℝ)*10000000 ≤ (invLimit d:ℝ)*scale := by exact_mod_cast raw
  norm_num only [scale,Nat.cast_ofNat] at hh he
  linarith

end OddMobius.Weighted.Sieve.Witness

namespace OddMobius.Weighted.Sieve
open ArithmeticFunction

def muEval : ℕ → ℕ → ℤ
  | 0,_ => 0
  | fuel+1,n =>
    if n=1 then 1 else
    let p := Factors.first n
    let t := n/p
    if t%p=0 then 0 else -muEval fuel t

theorem muEval_eq (fuel n : ℕ) (hn : 0<n) (bound : n<fuel) : muEval fuel n=moebius n := by
  induction fuel generalizing n with
  | zero => omega
  | succ fuel ih =>
    by_cases h1 : n=1
    · simp [muEval,h1]
    let p := n.minFac
    let t := n/p
    have hp : p.Prime := Nat.minFac_prime h1
    have fac : t*p=n := Nat.div_mul_cancel (Nat.minFac_dvd n)
    have lt : t<n := Nat.div_lt_self hn hp.one_lt
    have pos : 0<t := Nat.div_pos (Nat.le_of_dvd hn (Nat.minFac_dvd n)) hp.pos
    simp only [muEval,if_neg h1,Factors.first_eq]
    change (if t%p=0 then 0 else -muEval fuel t)=moebius n
    by_cases hsq : t%p=0
    · rw [if_pos hsq,moebius_eq_zero_of_not_squarefree]
      intro h
      apply Nat.squarefree_iff_prime_squarefree.mp h p hp
      rw [← fac]
      exact mul_dvd_mul_right (Nat.dvd_of_mod_eq_zero hsq) p
    · rw [if_neg hsq,ih t pos (by omega),← fac,
        isMultiplicative_moebius.2 ((hp.coprime_iff_not_dvd.mpr (fun hd => hsq (Nat.mod_eq_zero_of_dvd hd))).symm),
        moebius_apply_prime hp]
      ring

theorem selected_odd (s : Bool) (t : ℕ) :
    selected s (2*t+1) = (if s then decide (0 < muEval (2*t+2) (2*t+1)) else decide (muEval (2*t+2) (2*t+1)<0)) := by
  let k := 2*t+1
  have hk : 0<k := by dsimp [k];omega
  have he := (arithRow_spec (k+1) k (by omega)).1
  have ho : Odd k := ⟨t,rfl⟩
  change ((row k).1:ℝ)=(if Odd k then (moebius k:ℝ)/k.totient else 0) at he
  rw [if_pos ho] at he
  have ht : (0:ℝ)<k.totient := by exact_mod_cast Nat.totient_pos.mpr hk
  have hh : muEval (2*t+2) (2*t+1)=moebius k := muEval_eq _ k hk (by dsimp [k];omega)
  rw [hh]
  cases s
  · simp only [selected,Bool.false_eq_true,if_false,decide_eq_decide]
    change (row k).1<0 ↔ moebius k<0
    have hu : ((row k).1:ℝ)<0 ↔ (moebius k:ℝ)<0 := by
      rw [he, div_lt_iff₀ ht, zero_mul]
    exact_mod_cast hu
  · simp only [selected,if_true,decide_eq_decide]
    change 0<(row k).1 ↔ 0 < moebius k
    have hu : 0 < ((row k).1:ℝ) ↔ 0<(moebius k:ℝ) := by rw [he];exact div_pos_iff_of_pos_right ht
    exact_mod_cast hu

theorem selected_even (s : Bool) (k : ℕ) (he : k%2=0) : selected s k=false := by
  have h := (arithRow_spec (k+1) k (by omega)).1
  rw [(even_zero k he).1] at h
  have hz : (row k).1=0 := by exact_mod_cast h
  cases s <;> simp [selected,hz]

end OddMobius.Weighted.Sieve

namespace OddMobius.Weighted.Sieve
namespace Pages

def page (b : ℕ) := rankWord b

def pageCount (s : Bool) (v i : ℕ) :=
  let mask := (1 <<< i)-1
  if s then ((v >>> 128) % 65536) + population (v &&& mask)
  else (v >>> 144) + population ((v >>> 64) &&& mask)

def number (s : Bool) (t : ℕ) := pageCount s (page (t/64)) (t%64)
def bias (s : Bool) (q : ℕ) :=
  let v := biasValue (q-136)
  if s then v % 2^27 else v >>> 27

theorem rank_large (s : Bool) {k : ℕ} (hk : 4096 ≤ k) :
    rank s k = bias s (scale/k) + scale/k * number s ((k+1)/2) := by
  cases s <;> simp only [rank,counts,if_neg (Nat.not_lt.mpr hk),Bool.false_eq_true,if_false,if_true,
    bias,number,page,pageCount]

def span (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0,_ => true
  | n+1,i => f i && span f n (i+1)

theorem span_get {f : ℕ → Bool} {n start i : ℕ}
    (h : span f n start = true) (hl : start ≤ i) (hu : i < start+n) : f i = true := by
  induction n generalizing start with
  | zero => omega
  | succ n ih =>
    simp only [span,Bool.and_eq_true] at h
    rcases hl.eq_or_lt with he|he
    · simpa [←he] using h.1
    · exact ih h.2 (by omega) (by omega)

def following (s : Bool) (v w i : ℕ) :=
  if i=63 then pageCount s w 0 else pageCount s v (i+1)

def agrees (b v w i : ℕ) : Bool :=
  let n := 2*(64*b+i)+1
  let a := muEval (n+1) n
  decide (following true v w i = pageCount true v i + (if 0 < a then 1 else 0) ∧
    following false v w i = pageCount false v i + (if a < 0 then 1 else 0))

def pageOK (b : ℕ) : Bool :=
  span (agrees b (page b) (page (b+1))) (min 64 (61036-64*b)) 0

theorem following_eq (s : Bool) (t : ℕ) :
  following s (page (t/64)) (page (t/64+1)) (t%64) = number s (t+1) := by
  by_cases he : t%64=63
  · have hu : (t+1)/64=t/64+1 := by omega
    have hv : (t+1)%64=0 := by omega
    simp [following,number,he,hu,hv]
  · have hu : (t+1)/64=t/64 := by omega
    have hv : (t+1)%64=t%64+1 := by omega
    simp [following,number,he,hu,hv]

theorem number_inc (s : Bool) {t : ℕ} (ht : t < 61036) (h : pageOK (t/64) = true) :
    number s (t+1) = number s t + (if selected s (2*t+1) then 1 else 0) := by
  have hh := span_get (f:=agrees (t/64) (page (t/64)) (page (t/64+1)))
    (n:=min 64 (61036-64*(t/64))) (start:=0) (i:=t%64) h (by omega) (by omega)
  unfold agrees at hh
  have hv := of_decide_eq_true hh
  have he : 64*(t/64)+t%64=t := by omega
  rw [he] at hv
  rw [selected_odd]
  cases s
  · simpa only [following_eq,number,Bool.false_eq_true,if_false,decide_eq_true_eq,
      Nat.add_assoc] using hv.2
  · simpa only [following_eq,number,if_true,decide_eq_true_eq,Nat.add_assoc] using hv.1

def biasOK (q : ℕ) := decide
  (bias true q = bias true (q+1) + number true ((scale/(q+1)+1)/2) ∧
   bias false q = bias false (q+1) + number false ((scale/(q+1)+1)/2))

theorem bias_step (s : Bool) {q : ℕ} (h : biasOK q = true) :
    bias s q = bias s (q+1) + number s ((scale/(q+1)+1)/2) := by
  have hv := of_decide_eq_true h
  cases s
  · exact hv.2
  · exact hv.1
end Pages
end OddMobius.Weighted.Sieve

namespace OddMobius.Weighted.Sieve.Pages

theorem quotient_change {k : ℕ} (hl : 4096 ≤ k) (hu : k < 122072) :
    let a := scale/k
    let b := scale/(k+1)
    137 ≤ b ∧ b < 4096 ∧ a ≤ 4096 ∧
    (a=b ∨ (a=b+1 ∧ scale/(b+1)=k)) := by
  let a := scale/k
  let b := scale/(k+1)
  have hk : 0 < k := by omega
  have hks : 0 < k+1 := by omega
  have low : 137 ≤ b := by
    apply (Nat.le_div_iff_mul_le hks).2
    dsimp [scale]; omega
  have high : b < 4096 := by
    apply (Nat.div_lt_iff_lt_mul hks).2
    dsimp [scale]; omega
  have qa : a*k ≤ scale := Nat.div_mul_le_self _ _
  have qb : scale < (b+1)*(k+1) := (Nat.div_lt_iff_lt_mul hks).1 (by change b < b+1; omega)
  have ab : b ≤ a := by
    apply (Nat.le_div_iff_mul_le hk).2
    exact (Nat.mul_le_mul_left b (by omega : k ≤ k+1)).trans (Nat.div_mul_le_self _ _)
  have step : a < b+2 := by
    apply (Nat.div_lt_iff_lt_mul hk).2
    have hb : b+1 ≤ k := by omega
    nlinarith only [qb,hb]
  refine ⟨low,high,by change a ≤ 4096; omega,?_⟩
  change a=b ∨ (a=b+1 ∧ scale/(b+1)=k)
  rcases Nat.eq_or_lt_of_le ab with e|e
  · exact Or.inl e.symm
  · have he : a=b+1 := by omega
    refine Or.inr ⟨he,Nat.le_antisymm ?_ ?_⟩
    · have hh : scale/(b+1) < k+1 :=
        (Nat.div_lt_iff_lt_mul (by omega)).2 (by simpa only [Nat.mul_comm] using qb)
      omega
    · apply (Nat.le_div_iff_mul_le (by omega)).2
      rw [←he,Nat.mul_comm]
      exact qa
end OddMobius.Weighted.Sieve.Pages

namespace OddMobius.Weighted.Sieve.Pages
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkedTableGroup0 :
    (span pageOK 32 0 = true) ∧
    (span pageOK 32 32 = true) ∧
    (span pageOK 32 64 = true) ∧
    (span pageOK 32 96 = true) ∧
    (span pageOK 32 128 = true) ∧
    (span pageOK 32 160 = true) ∧
    (span pageOK 32 192 = true) ∧
    (span pageOK 32 224 = true) ∧
    (span pageOK 32 256 = true) ∧
    (span pageOK 32 288 = true) ∧
    (span pageOK 32 320 = true) ∧
    (span pageOK 32 352 = true) := by
  exact ⟨(by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel)⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkedTableGroup1 :
    (span pageOK 32 384 = true) ∧
    (span pageOK 32 416 = true) ∧
    (span pageOK 32 448 = true) ∧
    (span pageOK 32 480 = true) ∧
    (span pageOK 32 512 = true) ∧
    (span pageOK 32 544 = true) ∧
    (span pageOK 32 576 = true) ∧
    (span pageOK 32 608 = true) ∧
    (span pageOK 32 640 = true) ∧
    (span pageOK 32 672 = true) ∧
    (span pageOK 32 704 = true) ∧
    (span pageOK 32 736 = true) := by
  exact ⟨(by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel)⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkedTableGroup2 :
    (span pageOK 32 768 = true) ∧
    (span pageOK 32 800 = true) ∧
    (span pageOK 32 832 = true) ∧
    (span pageOK 32 864 = true) ∧
    (span pageOK 32 896 = true) ∧
    (span pageOK 26 928 = true) := by
  exact ⟨(by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel)⟩
set_option maxHeartbeats 0 in
theorem table_all {x : ℕ} (lo : 0 ≤ x) (hi : x < 954) : pageOK x = true := by
  generalize h : (x-0)/32=j
  have hj : j < 30 := by omega
  interval_cases j
  · exact span_get checkedTableGroup0.1 (by omega) (by omega)
  · exact span_get checkedTableGroup0.2.1 (by omega) (by omega)
  · exact span_get checkedTableGroup0.2.2.1 (by omega) (by omega)
  · exact span_get checkedTableGroup0.2.2.2.1 (by omega) (by omega)
  · exact span_get checkedTableGroup0.2.2.2.2.1 (by omega) (by omega)
  · exact span_get checkedTableGroup0.2.2.2.2.2.1 (by omega) (by omega)
  · exact span_get checkedTableGroup0.2.2.2.2.2.2.1 (by omega) (by omega)
  · exact span_get checkedTableGroup0.2.2.2.2.2.2.2.1 (by omega) (by omega)
  · exact span_get checkedTableGroup0.2.2.2.2.2.2.2.2.1 (by omega) (by omega)
  · exact span_get checkedTableGroup0.2.2.2.2.2.2.2.2.2.1 (by omega) (by omega)
  · exact span_get checkedTableGroup0.2.2.2.2.2.2.2.2.2.2.1 (by omega) (by omega)
  · exact span_get checkedTableGroup0.2.2.2.2.2.2.2.2.2.2.2 (by omega) (by omega)
  · exact span_get checkedTableGroup1.1 (by omega) (by omega)
  · exact span_get checkedTableGroup1.2.1 (by omega) (by omega)
  · exact span_get checkedTableGroup1.2.2.1 (by omega) (by omega)
  · exact span_get checkedTableGroup1.2.2.2.1 (by omega) (by omega)
  · exact span_get checkedTableGroup1.2.2.2.2.1 (by omega) (by omega)
  · exact span_get checkedTableGroup1.2.2.2.2.2.1 (by omega) (by omega)
  · exact span_get checkedTableGroup1.2.2.2.2.2.2.1 (by omega) (by omega)
  · exact span_get checkedTableGroup1.2.2.2.2.2.2.2.1 (by omega) (by omega)
  · exact span_get checkedTableGroup1.2.2.2.2.2.2.2.2.1 (by omega) (by omega)
  · exact span_get checkedTableGroup1.2.2.2.2.2.2.2.2.2.1 (by omega) (by omega)
  · exact span_get checkedTableGroup1.2.2.2.2.2.2.2.2.2.2.1 (by omega) (by omega)
  · exact span_get checkedTableGroup1.2.2.2.2.2.2.2.2.2.2.2 (by omega) (by omega)
  · exact span_get checkedTableGroup2.1 (by omega) (by omega)
  · exact span_get checkedTableGroup2.2.1 (by omega) (by omega)
  · exact span_get checkedTableGroup2.2.2.1 (by omega) (by omega)
  · exact span_get checkedTableGroup2.2.2.2.1 (by omega) (by omega)
  · exact span_get checkedTableGroup2.2.2.2.2.1 (by omega) (by omega)
  · exact span_get checkedTableGroup2.2.2.2.2.2 (by omega) (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkedOffsetGroup0 :
    (span biasOK 256 137 = true) ∧
    (span biasOK 256 393 = true) ∧
    (span biasOK 256 649 = true) ∧
    (span biasOK 256 905 = true) ∧
    (span biasOK 256 1161 = true) ∧
    (span biasOK 256 1417 = true) ∧
    (span biasOK 256 1673 = true) ∧
    (span biasOK 256 1929 = true) ∧
    (span biasOK 256 2185 = true) ∧
    (span biasOK 256 2441 = true) ∧
    (span biasOK 256 2697 = true) ∧
    (span biasOK 256 2953 = true) := by
  exact ⟨(by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel)⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkedOffsetGroup1 :
    (span biasOK 256 3209 = true) ∧
    (span biasOK 256 3465 = true) ∧
    (span biasOK 256 3721 = true) ∧
    (span biasOK 119 3977 = true) := by
  exact ⟨(by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel)⟩
set_option maxHeartbeats 0 in
theorem offset_all {x : ℕ} (lo : 137 ≤ x) (hi : x < 4096) : biasOK x = true := by
  generalize h : (x-137)/256=j
  have hj : j < 16 := by omega
  interval_cases j
  · exact span_get checkedOffsetGroup0.1 (by omega) (by omega)
  · exact span_get checkedOffsetGroup0.2.1 (by omega) (by omega)
  · exact span_get checkedOffsetGroup0.2.2.1 (by omega) (by omega)
  · exact span_get checkedOffsetGroup0.2.2.2.1 (by omega) (by omega)
  · exact span_get checkedOffsetGroup0.2.2.2.2.1 (by omega) (by omega)
  · exact span_get checkedOffsetGroup0.2.2.2.2.2.1 (by omega) (by omega)
  · exact span_get checkedOffsetGroup0.2.2.2.2.2.2.1 (by omega) (by omega)
  · exact span_get checkedOffsetGroup0.2.2.2.2.2.2.2.1 (by omega) (by omega)
  · exact span_get checkedOffsetGroup0.2.2.2.2.2.2.2.2.1 (by omega) (by omega)
  · exact span_get checkedOffsetGroup0.2.2.2.2.2.2.2.2.2.1 (by omega) (by omega)
  · exact span_get checkedOffsetGroup0.2.2.2.2.2.2.2.2.2.2.1 (by omega) (by omega)
  · exact span_get checkedOffsetGroup0.2.2.2.2.2.2.2.2.2.2.2 (by omega) (by omega)
  · exact span_get checkedOffsetGroup1.1 (by omega) (by omega)
  · exact span_get checkedOffsetGroup1.2.1 (by omega) (by omega)
  · exact span_get checkedOffsetGroup1.2.2.1 (by omega) (by omega)
  · exact span_get checkedOffsetGroup1.2.2.2 (by omega) (by omega)

end OddMobius.Weighted.Sieve.Pages

namespace OddMobius.Weighted.Sieve.Pages

theorem half_step (s : Bool) {k : ℕ} (hk : k < 122072)
    (tab : ∀ x < 954, pageOK x = true) :
    number s ((k+1+1)/2) = number s ((k+1)/2) + (if selected s (k+1) then 1 else 0) := by
  by_cases he : k%2=0
  · let t := k/2
    have eq : k=2*t := by dsimp [t];omega
    rw [eq]
    have ht : t < 61036 := by omega
    have h := number_inc s ht (tab _ (by omega))
    rw [show (2*t+1+1)/2=t+1 by omega,show (2*t+1)/2=t by omega]
    exact h
  · rw [selected_even s (k+1) (by omega),show (k+1+1)/2=(k+1)/2 by omega]
    simp

theorem rank_step (s : Bool) {k : ℕ} (hl : 4096 ≤ k) (hk : k < 122072)
    (tab : ∀ x < 954, pageOK x = true) (off : ∀ q, 137 ≤ q → q < 4096 → biasOK q = true) :
    rank s (k+1) = rank s k + (if selected s (k+1) then scale/(k+1) else 0) := by
  rw [rank_large s (by omega : 4096 ≤ k+1),rank_large s hl,half_step s hk tab]
  obtain ⟨lo,hi,_,eq|⟨eq,e⟩⟩ := quotient_change hl hk
  · rw [eq]
    split <;> simp_all [Nat.mul_add,Nat.add_assoc]
  · have hb := bias_step s (off _ lo hi)
    rw [e] at hb
    rw [eq,hb]
    split <;> simp_all [Nat.mul_add,Nat.add_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem progression_large {k : ℕ} (hl : 4096 ≤ k) (hk : k < 122072)
    (tab : ∀ x < 954, pageOK x = true) (off : ∀ q, 137 ≤ q → q < 4096 → biasOK q = true) :
    progression k = true := by
  apply decide_eq_true
  apply Prod.ext
  · simpa only [rank,selected,if_true,decide_eq_true_eq] using rank_step true hl hk tab off
  · simpa only [rank,selected,Bool.false_eq_true,if_false,decide_eq_true_eq] using rank_step false hl hk tab off

theorem initial_get {n k : ℕ} (h : block n k = true) {i : ℕ} (hl : k ≤ i)
    (hu : i < k+n) : progression i = true := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    simp only [block,Bool.and_eq_true] at h
    rcases hl.eq_or_lt with he|he
    · simpa [←he] using h.1
    · exact ih h.2 (by omega) (by omega)
end OddMobius.Weighted.Sieve.Pages

namespace OddMobius.Weighted.Sieve.Pages
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem initialA : block 2048 0 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem initialB : block 2048 2048 = true := by decide +kernel
theorem initial {k : ℕ} (hk : k < 4096) : progression k = true := by
  by_cases h : k < 2048
  · exact initial_get initialA (by omega) (by omega)
  · exact initial_get initialB (by omega) (by omega)
end OddMobius.Weighted.Sieve.Pages

namespace OddMobius.Weighted.Sieve
theorem progression_all {k : ℕ} (hk : k < 122072) : progression k = true := by
  rcases lt_or_ge k 4096 with h|h
  · exact Pages.initial h
  · exact Pages.progression_large h hk (fun _ h => Pages.table_all (by omega) h)
      (fun _ l u => Pages.offset_all l u)
end OddMobius.Weighted.Sieve

namespace OddMobius.Weighted.Grid
open Packed Sieve Finset

structure EdgeCut where
  low : ℕ
  high : ℕ
  lowRanks : ℕ × ℕ
  highRanks : ℕ × ℕ

def edgeCut (l u z : ℕ) : EdgeCut :=
  let a := cut l z
  let b := cut u z
  ⟨a,b,counts a,counts b⟩

def costPair (a b : EdgeCut) (lo hi : ℤ) : ℤ :=
  let slack := (a.high:ℤ)-b.low
  let sure := b.high ≤ a.low
  hi * (if 0 ≤ hi then (a.highRanks.1:ℤ)-b.lowRanks.1+slack else
      if sure then (a.lowRanks.1:ℤ)-b.highRanks.1 else 0) +
  (-lo) * (if 0 ≤ -lo then (a.highRanks.2:ℤ)-b.lowRanks.2+slack else
      if sure then (a.lowRanks.2:ℤ)-b.highRanks.2 else 0)

def fromCuts (a b : EdgeCut) (i : ℕ) : ℤ :=
  if a.high ≤ b.low then 0 else costPair a b (bounds i).1 (bounds i).2

theorem cut_eval (l u i : ℕ) (hi : i < 592) :
    fromCuts (edgeCut l u (start i)) (edgeCut l u (start (i+1))) i = bigCharge l u i := by
  have h := (cell_spec i hi).1
  have h' := (cell_spec i hi).2.1
  have hu : start (i+1)-1+1=start (i+1) := by omega
  by_cases empty : cut u (start i) ≤ cut l (start (i+1)) <;>
    by_cases sure : cut u (start (i+1)) ≤ cut l (start i) <;>
    by_cases p : 0 ≤ (bounds i).2 <;> by_cases n : 0 ≤ -(bounds i).1 <;>
    simp [fromCuts,edgeCut,bigCharge,cost,hu,costPair,charge,upperMass,lowerMass,rank,empty,sure,p,n]

def rolling (l u : ℕ) : ℕ → ℕ → EdgeCut → ℤ
  | 0,_,_ => 0
  | n+1,i,a =>
    let b := edgeCut l u (start (i+1))
    fromCuts a b i + rolling l u n (i+1) b

theorem rolling_sum (l u n j : ℕ) (hj : j+n ≤ 592) :
    rolling l u n j (edgeCut l u (start j)) = ∑ i ∈ range n, bigCharge l u (j+i) := by
  induction n generalizing j with
  | zero => simp [rolling]
  | succ n ih =>
    rw [rolling,cut_eval l u j (by omega),ih (j+1) (by omega),Finset.sum_range_succ']
    simp only [Nat.add_zero,Nat.add_right_comm j 1,Nat.add_assoc]
    abel

def rollingPrice (l u : ℕ) : ℤ :=
  (∑ k ∈ Icc 1 31, (smallCharge true l u k + smallCharge false l u k)) +
    rolling l u 592 0 (edgeCut l u (start 0))
theorem rollingPrice_eq (l u : ℕ) : rollingPrice l u = price l u := by
  simp only [rollingPrice,price,rolling_sum l u 592 0 (by decide),Nat.zero_add]
end OddMobius.Weighted.Grid

namespace OddMobius.Weighted.Grid
open Finset Sieve

def outerPages : ℕ → ℕ
  | 0 => 0x2e500000ae00000291000009cc000024e000008c4000022b0000089800002130000080000001000000020000000400000008000000100000002000
  | 1 => 0x92900002244000080000001fcc000076c00001be400006a60000192800006000000159000004d300001164000040000000ff0000039300000ccc00
  | 2 => 0x131400004884000115e000042cc000100000003e5c0000efc000039a80000dd6000034680000c4e00002eb00000b1a00002a540000a270000272400
  | 3 => 0x2337000088800002117000080000001f9b000079fc0001d58000070a80001b090000680000018ff00005fe000016fb00005868000153c0000505c00
  | 4 => 0x37760000d79400034600000cbe800031800000c06c0002ed40000b63c0002c3d0000ac4400029ea0000a28c0002775000099e8000257d0000914400
  | 5 => 0x511500013cd00004d8400012e8c00049fe000120d80004683000113a400043380001067400040000000fe340003df40000f1240003aaf0000e49000
  | 6 => 0x72000001be5c0006d210001aba800068c4000199b0000642d000187e0000602e000178000005c2a0001688c0005823000159b8000548d00014ae400
  | 7 => 0x98df00025990000939e000245100008e8000023000000898000021c04000848f000208a000080000001fb000007bd90001e61800076dd0001d1f000
  | 8 => 0xcbbc000320b0000c4a400030510000be140002ea54000b7810002d078000b1000002b650000aa9100029db4000a480000286e00009eb400026f1c00
  | 9 => 0x107f300040efc00100000003f6d8000f9480003d428000f0cc0003b3b4000e90a000394ec000e1ab00037668000d9bc000357b8000d2d200033c5400
  | 10 => 0x14fb500052d4c00146b3000507680013d0a0004e00000133800004bab00012a0000049698001213d00047388001186200045144001104900042ec800
  | 11 => 0x1aa0600068fb80019d7b00065e50001914300062e0000185ba0006010c0017a990005d2640016f400005a80000164dc00057fa80015a890005550000
  | 12 => 0x212fa00083208002060000080000001fac30007ccc8001ec00000793ec001ddf800075d00001d0ae000728d0001c4040006f500001b6b50006c0c000
  | 13 => 0x284dd0009f38000275880009b774002664300097b0c00257830009414c0024900000909000023b360008d0000022d21000899b80021fbb0008640000
  | 14 => 0x3102a000c1c00002fdb9000bd33c002eb1b000b8800002d8c0000b3e0c002c710000afaac002b65a000ab700002a56a000a71e40029414000a320000
  | 15 => 0x3b4b1000ea6840039e9b000e4f900038900000df938003742e000da42c0035ea5000d53a00034b12000d04fc003375c000cb738003237c000c690000
  | 16 => 0x46179001158000044ae40010fff4004348e0010a8880041f910010539c0040a8800100000003fa80000fb8b0003e2cb000f5d6c003cbb3000eff0000
  | 17 => 0x5220e001456a0005090a0013f0e0004efc000138d00004d71800132c00004beba0012cc10004a6e500126c480048f1300120ef400478440011b20000
  | 18 => 0x5fe000017bf4c005e0ec00174ab0005c4360016d99c005a7dc001666600058c6d0015fc70005717a0015906c00556b5001524cc0053b980014bc6800
  | 19 => 0x6fea3001bb47c006dc00001b2be8006ba00001aa600006994b001a239000678e00019a4140065982001926a80063a830018ab2c0061bc20018330000
  | 20 => 0x81fa8002040000080000001fb6e4007da00001f1e20007b4c0001e88bc0078f8c001df4000076a63001d606800745d5001ccf280072200001c40e000
  | 21 => 0x9314100247b840090d000023eb00008e8e100235ca4008c5c00022d370008a40000224b4c00881ee0021c4a000860de0021426000840000020beb000
  | 22 => 0xa62fd00293c0000a3b4700289f9800a141800280200009ec5100276300009c6040026cb2c009a000002634000097aa20025a13400955aa00250e0000
  | 23 => 0xbb49a002e7ad000b88ca002dcc0000b5da1002d1fb800b3228002c760000b0865002bcdd800ade9d002b27a400ab4c4002a803000a8b6d0029dba000
  | 24 => 0xd2b5000344b0000cfa160033867800cca080032c83400c9993003208e000c6a6600314c0000c3bea003093b800c0e0d002fde4c00be143002f2b4800
  | 25 => 0xeca00003ab88800e92e60039def000e5d2c003909dc00e28000038360000df3e30037683000dc07600369ba000d8dba0035d2c800d5bfe00350ebc00
  | 26 => 0xee6b2803b971c00
  | _ => 0
def outer (i : ℕ) := (outerPages (i/16) >>> (30*(i%16))) % 1073741824
def momentFloor : ℕ → ℕ
  | 0 => 13064430
  | 1 => 13042860
  | 2 => 13034643
  | 3 => 13041434
  | 4 => 13056619
  | 5 => 13068070
  | 6 => 13048651
  | 7 => 13041273
  | 8 => 13038742
  | 9 => 13047518
  | 10 => 13062042
  | 11 => 13072374
  | 12 => 13081059
  | 13 => 13086861
  | 14 => 13090525
  | 15 => 13092657
  | 16 => 13093788
  | _ => 0

def octave (l : ℕ) := Nat.log2 (l/8192)

def admitted (i : ℕ) : Bool :=
  let l := outer i
  let stop := outer (i+1)
  let j := octave l
  decide (l<stop ∧ stop≤1000000000 ∧ j<17 ∧ 8192*2^j≤l ∧ stop≤8192*2^(j+1) ∧
    (12200000:ℤ)*16777216*10000000 + max 0 (rollingPrice l (stop-1)) * ((j+14:ℕ)*6931480:ℕ) ≤
      (momentFloor j:ℤ)*16777216*10000000)

def segment : ℕ → ℕ → Bool
  | 0,_ => true
  | n+1,i => admitted i && segment n (i+1)

theorem segment_spec {i a n : ℕ} (hl : a ≤ i) (hu : i<a+n) (h : segment n a=true) : admitted i=true := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    simp only [segment,Bool.and_eq_true] at h
    rcases hl.eq_or_lt with he|hlt
    · simpa [he] using h.1
    · exact ih (by omega) (by omega) h.2

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem checkedCertifiedGroup0 :
    (segment 8 0=true) ∧
    (segment 8 8=true) ∧
    (segment 8 16=true) ∧
    (segment 8 24=true) ∧
    (segment 8 32=true) ∧
    (segment 8 40=true) ∧
    (segment 8 48=true) ∧
    (segment 8 56=true) ∧
    (segment 8 64=true) ∧
    (segment 8 72=true) ∧
    (segment 8 80=true) ∧
    (segment 8 88=true) := by
  exact ⟨(by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel)⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem checkedCertifiedGroup1 :
    (segment 8 96=true) ∧
    (segment 8 104=true) ∧
    (segment 8 112=true) ∧
    (segment 8 120=true) ∧
    (segment 8 128=true) ∧
    (segment 8 136=true) ∧
    (segment 8 144=true) ∧
    (segment 8 152=true) ∧
    (segment 8 160=true) ∧
    (segment 8 168=true) ∧
    (segment 8 176=true) ∧
    (segment 8 184=true) := by
  exact ⟨(by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel)⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem checkedCertifiedGroup2 :
    (segment 8 192=true) ∧
    (segment 8 200=true) ∧
    (segment 8 208=true) ∧
    (segment 8 216=true) ∧
    (segment 8 224=true) ∧
    (segment 8 232=true) ∧
    (segment 8 240=true) ∧
    (segment 8 248=true) ∧
    (segment 8 256=true) ∧
    (segment 8 264=true) ∧
    (segment 8 272=true) ∧
    (segment 8 280=true) := by
  exact ⟨(by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel)⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem checkedCertifiedGroup3 :
    (segment 8 288=true) ∧
    (segment 8 296=true) ∧
    (segment 8 304=true) ∧
    (segment 8 312=true) ∧
    (segment 8 320=true) ∧
    (segment 8 328=true) ∧
    (segment 8 336=true) ∧
    (segment 8 344=true) ∧
    (segment 8 352=true) ∧
    (segment 8 360=true) ∧
    (segment 8 368=true) ∧
    (segment 8 376=true) := by
  exact ⟨(by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel)⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem checkedCertifiedGroup4 :
    (segment 8 384=true) ∧
    (segment 8 392=true) ∧
    (segment 8 400=true) ∧
    (segment 8 408=true) ∧
    (segment 1 416=true) := by
  exact ⟨(by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel),
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
theorem admitted_all (i : ℕ) (hi : i<417) : admitted i=true := by
  have hq : i/8<53 := by omega
  generalize eq : i/8=idx at *
  interval_cases idx
  · exact segment_spec (by omega) (by omega) checkedCertifiedGroup0.1
  · exact segment_spec (by omega) (by omega) checkedCertifiedGroup0.2.1
  · exact segment_spec (by omega) (by omega) checkedCertifiedGroup0.2.2.1
  · exact segment_spec (by omega) (by omega) checkedCertifiedGroup0.2.2.2.1
  · exact segment_spec (by omega) (by omega) checkedCertifiedGroup0.2.2.2.2.1
  · exact segment_spec (by omega) (by omega) checkedCertifiedGroup0.2.2.2.2.2.1
  · exact segment_spec (by omega) (by omega) checkedCertifiedGroup0.2.2.2.2.2.2.1
  · exact segment_spec (by omega) (by omega) checkedCertifiedGroup0.2.2.2.2.2.2.2.1
  · exact segment_spec (by omega) (by omega) checkedCertifiedGroup0.2.2.2.2.2.2.2.2.1
  · exact segment_spec (by omega) (by omega) checkedCertifiedGroup0.2.2.2.2.2.2.2.2.2.1
  · exact segment_spec (by omega) (by omega) checkedCertifiedGroup0.2.2.2.2.2.2.2.2.2.2.1
  · exact segment_spec (by omega) (by omega) checkedCertifiedGroup0.2.2.2.2.2.2.2.2.2.2.2
  · exact segment_spec (by omega) (by omega) checkedCertifiedGroup1.1
  · exact segment_spec (by omega) (by omega) checkedCertifiedGroup1.2.1
  · exact segment_spec (by omega) (by omega) checkedCertifiedGroup1.2.2.1
  · exact segment_spec (by omega) (by omega) checkedCertifiedGroup1.2.2.2.1
  · exact segment_spec (by omega) (by omega) checkedCertifiedGroup1.2.2.2.2.1
  · exact segment_spec (by omega) (by omega) checkedCertifiedGroup1.2.2.2.2.2.1
  · exact segment_spec (by omega) (by omega) checkedCertifiedGroup1.2.2.2.2.2.2.1
  · exact segment_spec (by omega) (by omega) checkedCertifiedGroup1.2.2.2.2.2.2.2.1
  · exact segment_spec (by omega) (by omega) checkedCertifiedGroup1.2.2.2.2.2.2.2.2.1
  · exact segment_spec (by omega) (by omega) checkedCertifiedGroup1.2.2.2.2.2.2.2.2.2.1
  · exact segment_spec (by omega) (by omega) checkedCertifiedGroup1.2.2.2.2.2.2.2.2.2.2.1
  · exact segment_spec (by omega) (by omega) checkedCertifiedGroup1.2.2.2.2.2.2.2.2.2.2.2
  · exact segment_spec (by omega) (by omega) checkedCertifiedGroup2.1
  · exact segment_spec (by omega) (by omega) checkedCertifiedGroup2.2.1
  · exact segment_spec (by omega) (by omega) checkedCertifiedGroup2.2.2.1
  · exact segment_spec (by omega) (by omega) checkedCertifiedGroup2.2.2.2.1
  · exact segment_spec (by omega) (by omega) checkedCertifiedGroup2.2.2.2.2.1
  · exact segment_spec (by omega) (by omega) checkedCertifiedGroup2.2.2.2.2.2.1
  · exact segment_spec (by omega) (by omega) checkedCertifiedGroup2.2.2.2.2.2.2.1
  · exact segment_spec (by omega) (by omega) checkedCertifiedGroup2.2.2.2.2.2.2.2.1
  · exact segment_spec (by omega) (by omega) checkedCertifiedGroup2.2.2.2.2.2.2.2.2.1
  · exact segment_spec (by omega) (by omega) checkedCertifiedGroup2.2.2.2.2.2.2.2.2.2.1
  · exact segment_spec (by omega) (by omega) checkedCertifiedGroup2.2.2.2.2.2.2.2.2.2.2.1
  · exact segment_spec (by omega) (by omega) checkedCertifiedGroup2.2.2.2.2.2.2.2.2.2.2.2
  · exact segment_spec (by omega) (by omega) checkedCertifiedGroup3.1
  · exact segment_spec (by omega) (by omega) checkedCertifiedGroup3.2.1
  · exact segment_spec (by omega) (by omega) checkedCertifiedGroup3.2.2.1
  · exact segment_spec (by omega) (by omega) checkedCertifiedGroup3.2.2.2.1
  · exact segment_spec (by omega) (by omega) checkedCertifiedGroup3.2.2.2.2.1
  · exact segment_spec (by omega) (by omega) checkedCertifiedGroup3.2.2.2.2.2.1
  · exact segment_spec (by omega) (by omega) checkedCertifiedGroup3.2.2.2.2.2.2.1
  · exact segment_spec (by omega) (by omega) checkedCertifiedGroup3.2.2.2.2.2.2.2.1
  · exact segment_spec (by omega) (by omega) checkedCertifiedGroup3.2.2.2.2.2.2.2.2.1
  · exact segment_spec (by omega) (by omega) checkedCertifiedGroup3.2.2.2.2.2.2.2.2.2.1
  · exact segment_spec (by omega) (by omega) checkedCertifiedGroup3.2.2.2.2.2.2.2.2.2.2.1
  · exact segment_spec (by omega) (by omega) checkedCertifiedGroup3.2.2.2.2.2.2.2.2.2.2.2
  · exact segment_spec (by omega) (by omega) checkedCertifiedGroup4.1
  · exact segment_spec (by omega) (by omega) checkedCertifiedGroup4.2.1
  · exact segment_spec (by omega) (by omega) checkedCertifiedGroup4.2.2.1
  · exact segment_spec (by omega) (by omega) checkedCertifiedGroup4.2.2.2.1
  · exact segment_spec (by omega) (by omega) checkedCertifiedGroup4.2.2.2.2

theorem outer_exists (x : ℕ) (lo : 8192≤x) (hi : x<1000000000) :
    ∃ i<417, outer i≤x ∧ x<outer (i+1) := by
  have aux (b : ℕ) (hl : x<outer b) : ∃ i<b, outer i≤x ∧ x<outer (i+1) := by
    induction b with
    | zero => change x<8192 at hl;omega
    | succ b ih =>
      by_cases h : x<outer b
      · obtain ⟨i,hi,h1,h2⟩ := ih h; exact ⟨i,by omega,h1,h2⟩
      · exact ⟨b,by omega,by omega,hl⟩
  exact aux 417 hi

end OddMobius.Weighted.Grid

namespace OddMobius.Weighted.Grid
open Finset Real Packed Sieve Sieve.Witness
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor_certified (j : Fin 17) :
    momentFloor j.val*1000*10000000 + 694*tally invLimit j.val ≤ 13099700*1000*10000000 := by
  revert j
  decide +kernel

theorem weighted_prefix (steps : ∀ k < 122072, progression k = true)
    (cells : ∀ i < 417, admitted i = true) (x : ℕ) (lo : 3000≤x) (hi : x<1000000000) : 61/50 ≤ negLogSum x := by
  rcases le_or_gt x 8192 with small|large
  · exact first_weighted lo (by omega)
  obtain ⟨i,ih,l,u⟩ := outer_exists x large.le hi
  have hs := of_decide_eq_true (cells i ih)
  change outer i < outer (i+1) ∧ outer (i+1)≤1000000000 ∧ octave (outer i)<17 ∧
    8192*2^(octave (outer i)) ≤ outer i ∧ outer (i+1)≤8192*2^(octave (outer i)+1) ∧ _ at hs
  obtain ⟨h0,h1,hj,hl,hu,pr⟩ := hs
  rw [rollingPrice_eq] at pr
  exact threshold (l:=outer i) (u:=outer (i+1)-1) (j:=octave (outer i))
    (m:=momentFloor (octave (outer i))) (fun _ hx => tight_mass hx) certificate invLimit
    (fun d k hd hlow hhigh hc =>
      mass_envelope d k hd hlow hhigh hc (fun i hi => steps _ (by omega)))
    (fun i hi => steps _ (by omega)) large l (by omega) (by omega)
    hj hl (by omega) (floor_certified ⟨_,hj⟩) pr

theorem weighted_host (steps : ∀ k < 122072, progression k = true)
    (cells : ∀ i < 417, admitted i = true) : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R3_H3_R1.H2 := by
  intro x hl hu
  rw [original_weighted]
  exact weighted_prefix steps cells x hl hu
end OddMobius.Weighted.Grid

theorem OddMobius.weighted_verified : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R3_H3_R1.H2 :=
  OddMobius.Weighted.Grid.weighted_host (fun _ hk => OddMobius.Weighted.Sieve.progression_all hk)
    OddMobius.Weighted.Grid.admitted_all

theorem OddMobius.preceding_sieve_bound : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R3.H3 :=
  OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R3_H3_R1.main OddMobius.ordinary_host OddMobius.weighted_verified

theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R3_H3_R1.H2 := OddMobius.weighted_verified
