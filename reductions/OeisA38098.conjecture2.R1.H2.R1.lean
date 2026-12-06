import OMAReductions.R_OeisA38098_conjecture2_R1
import Mathlib

/-!
# A fourth-moment criterion for prime densities at consecutive squares

Let x = n², h = 2n+1 and L = log x. The global prime-density lower bound
of Axler leaves an allowance u = h(1/L + 2/L² + 5.97/L³) for the positive
excess of the Chebyshev psi function over the interval length. Fix
d = ⌊h/(256L)⌋. Every interval of length h+d beginning at x-j, 0 ≤ j ≤ d,
contains the original square interval. A violation at x would therefore
make each of the d+1 positive excesses exceed u-d.

This yields the full strict-decrease implication starting at n = 15647.
The localized fourth-moment estimate is an explicit open hypothesis.
The lemma moment_of_envelope gives a sufficient check at individual n.
The theorem eventually_of_global shows that a dyadic fourth-moment bound
n⁴√n, summed over all integer starts in [x/2, 2x], suffices for eventual
strict decrease.

C. Axler, Effective estimates for some functions defined over primes, Integers 24
(2024), A34, Corollary 5, Table 6, last row.
https://math.colgate.edu/~integers/y34/y34.pdf
D. Bazzanella, The exceptional set for the distribution of primes between
consecutive powers, Lemma 1, for a related method of passing from isolated
exceptions to blocks of exceptional starts.
https://iris.polito.it/handle/11583/1841396

Credit: @rongou
-/

namespace OMA.R_OeisA38098_conjecture2_R1_H2_R1
open Finset Real Filter
open ArithmeticFunction hiding log

/-- A weakened form of Axler, Integers 24 (2024), A34, Corollary 5, Table 6. -/
def H1 : Prop := ∀ x : ℕ, 15647^2 ≤ x →
  let L := log (x:ℝ)
  (x:ℝ)*(1/L+1/L^2+2/L^3+5.97/L^4) < (x.primeCounting:ℝ)

/-- A fourth moment of the positive excess in the Chebyshev psi function.
Each interval in the sum has the same length. -/
def H2 : Prop := ∀ n : ℕ, 15646<n →
  let x := n^2
  let h := 2*n+1
  let L := Real.log (x:ℝ)
  let u := (h:ℝ)*(1/L+2/L^2+5.97/L^3)
  let d := ⌊((h:ℝ)/L)/256⌋₊
  (∑ j ∈ Finset.range (d+1),
    (max 0 (Chebyshev.psi (x-j+(h+d):ℕ) - Chebyshev.psi (x-j:ℕ) - (h+d:ℕ)))^4)
    ≤ ((d:ℝ)+1)*(u-d)^4

theorem slack_ge {h L : ℝ} (hp : 0 ≤ h) (lp : 0 < L) :
    h/L ≤ h*(1/L+2/L^2+5.97/L^3) := by
  calc
    _ = h*(1/L) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [show 0≤2/L^2 by positivity, show 0≤5.97/L^3 by positivity] : 1/L ≤ 1/L+2/L^2+5.97/L^3) hp

theorem prime_weight {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) :
    ((y.primeCounting:ℝ)-x.primeCounting)*log x ≤
      Chebyshev.psi y - Chebyshev.psi x := by
  let P := (Nat.primesLE y) \ (Nat.primesLE x)
  have sub : x.primesLE ⊆ y.primesLE := by
    intro p hp
    obtain ⟨px,pr⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨px.trans hxy,pr⟩
  have card : (P.card:ℝ) = (y.primeCounting:ℝ)-x.primeCounting := by
    dsimp [P]
    rw [card_sdiff_of_subset sub,Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_card_eq_primeCounting,Nat.cast_sub (Nat.monotone_primeCounting hxy)]
  have mem (p : ℕ) (hp : p∈P) : x<p ∧ p≤y ∧ p.Prime := by
    obtain ⟨py,nx⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨py,pr⟩ := Nat.mem_primesLE.mp py
    exact ⟨by by_contra! le; exact nx (Nat.mem_primesLE.mpr ⟨le,pr⟩),py,pr⟩
  have split : (Ioc 0 x) ∪ (Ioc x y) = Ioc 0 y := by
    ext p; simp only [mem_union,mem_Ioc]; omega
  have dis : Disjoint (Ioc 0 x) (Ioc x y) := by
    rw [Finset.disjoint_left]; intro p a b
    exact (Finset.mem_Ioc.mp b).1.not_ge (Finset.mem_Ioc.mp a).2
  have sum : Chebyshev.psi y - Chebyshev.psi x = ∑ i ∈ Ioc x y, vonMangoldt i := by
    simp only [Chebyshev.psi,Nat.floor_natCast]
    rw [←split, Finset.sum_union dis]; ring
  rw [sum,←card,←nsmul_eq_mul,←Finset.sum_const]
  calc
    _ ≤ ∑ p ∈ P, vonMangoldt p := by
      apply Finset.sum_le_sum
      intro p hp
      rw [vonMangoldt_apply_prime (mem p hp).2.2]
      apply Real.log_le_log (by exact_mod_cast hx)
      exact_mod_cast (mem p hp).1.le
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp; exact Finset.mem_Ioc.mpr ⟨(mem p hp).1,(mem p hp).2.1⟩
      · intro p hp hn; exact vonMangoldt_nonneg

/-- Shifting a longer interval to the left gives many intervals that contain
the original one. An exceptional excess persists in every such interval. -/
theorem inertia {F : ℕ → ℝ} (mono : Monotone F) (x h d : ℕ)
    (u : ℝ) (du : (d:ℝ) ≤ u)
    (mom : (∑ j ∈ Finset.range (d+1),
        (max 0 (F (x-j+(h+d)) - F (x-j) - (h+d:ℕ)))^4) ≤
      ((d:ℝ)+1)*(u-d)^4) : F (x+h) - F x ≤ h+u := by
  by_contra! bad
  have point (j : ℕ) (hj : j ∈ Finset.range (d+1)) :
      (u-d)^4 < (max 0 (F (x-j+(h+d))-F (x-j)-(h+d:ℕ)))^4 := by
    have jle := Finset.mem_range.mp hj
    have a := mono (Nat.sub_le x j)
    have b := mono (show x+h ≤ x-j+(h+d) by omega)
    have v : u-d < F (x-j+(h+d))-F (x-j)-(h+d:ℕ) := by push_cast; linarith
    exact pow_lt_pow_left₀ (v.trans_le (le_max_right _ _)) (sub_nonneg.mpr du) (by decide)
  have gt := Finset.sum_lt_sum (fun i h => (point i h).le)
    ⟨0,Finset.mem_range.mpr (by omega),point 0 (Finset.mem_range.mpr (by omega))⟩
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,Nat.cast_one] at gt
  push_cast at mom
  exact (not_lt_of_ge mom) gt

theorem density_margin {x y p q L b : ℝ} (xp : 0 < x) (yx : x<y) (lp : 0<L)
    (lower : x*b < p) (upper : (q-p)*L ≤ (y-x)*b*L) : q/y < p/x := by
  rw [div_lt_div_iff₀ (xp.trans yx) xp]
  have g := (mul_le_mul_iff_left₀ lp).mp upper
  have z := mul_lt_mul_of_pos_left lower (sub_pos.mpr yx)
  have w := mul_le_mul_of_nonneg_right g xp.le
  nlinarith only [z,w]

theorem eventual_step (h1 : H1) (n : ℕ) (hn : 15646<n)
    (moment :
      let x := n^2
      let h := 2*n+1
      let L := Real.log (x:ℝ)
      let u := (h:ℝ)*(1/L+2/L^2+5.97/L^3)
      let d := ⌊((h:ℝ)/L)/256⌋₊
      (∑ j ∈ Finset.range (d+1),
        (max 0 (Chebyshev.psi (x-j+(h+d):ℕ) - Chebyshev.psi (x-j:ℕ) - (h+d:ℕ)))^4)
        ≤ ((d:ℝ)+1)*(u-d)^4) :
    (((n+1)^2).primeCounting:ℚ)/((n:ℚ)+1)^2 < ((n^2).primeCounting:ℚ)/(n:ℚ)^2 := by
  let x := n^2
  let h := 2*n+1
  let L := Real.log (x:ℝ)
  let u := (h:ℝ)*(1/L+2/L^2+5.97/L^3)
  let d := ⌊((h:ℝ)/L)/256⌋₊
  have xmin : 15647^2 ≤ x := Nat.pow_le_pow_left (by omega) 2
  have xpr : (1:ℝ)<x := by exact_mod_cast (by omega : 1<x)
  have lp := Real.log_pos xpr
  have lp' : 0<L := lp
  have up : 0 ≤ (h:ℝ)/L := by positivity
  have sm := slack_ge (Nat.cast_nonneg h) lp'
  have du : (d:ℝ) ≤ u :=
    (Nat.floor_le (by positivity : 0≤((h:ℝ)/L)/256)).trans ((by linarith : ((h:ℝ)/L)/256≤(h:ℝ)/L).trans sm)
  have mono : Monotone (fun v : ℕ => Chebyshev.psi v) := fun a b ab =>
    Chebyshev.psi_mono (by exact_mod_cast ab)
  have weighted := inertia mono x h d u du moment
  have order : x < x+h := Nat.lt_add_of_pos_right (by dsimp [h]; omega)
  have orderR : (x:ℝ) < (x+h:ℕ) := by exact_mod_cast order
  have wt := prime_weight (by omega : 0<x) order.le
  have rg := density_margin (by linarith : (0:ℝ)<x) orderR lp (h1 x xmin)
    (show ((((x+h).primeCounting:ℝ)-x.primeCounting)*Real.log x) ≤
        (((x+h:ℕ):ℝ)-x)*(1/L+1/L^2+2/L^3+5.97/L^4)*L by
      calc
        _ ≤ _ := wt.trans weighted
        _ = _ := by dsimp [u]; push_cast; field_simp; ring)
  have same : (n+1)^2 = x+h := by dsimp [x,h]; ring
  rw [←Rat.cast_lt (K:=ℝ)]
  push_cast
  rw [←same] at rg
  simpa only [x,Nat.cast_pow,Nat.cast_add,Nat.cast_one] using rg

theorem square_decrease (h1 : H1) (h2 : H2) (n : ℕ) (hn : 15646<n) :
    (((n+1)^2).primeCounting:ℚ)/((n:ℚ)+1)^2 < ((n^2).primeCounting:ℚ)/(n:ℚ)^2 :=
  eventual_step h1 n hn (h2 n hn)

/-- The union of the shifted intervals gives a single sufficient check for
the localized moment. Monotonicity is the only input about the function. -/
theorem moment_of_envelope {F : ℕ → ℝ} (mono : Monotone F) (x h d : ℕ)
    (u : ℝ) (du : (d:ℝ) ≤ u)
    (bound : F (x+h+d) - F (x-d) ≤ h+u) :
    (∑ j ∈ Finset.range (d+1),
      (max 0 (F (x-j+(h+d)) - F (x-j) - (h+d:ℕ)))^4) ≤
      ((d:ℝ)+1)*(u-d)^4 := by
  have one (j : ℕ) (hj : j ∈ Finset.range (d+1)) :
      (max 0 (F (x-j+(h+d)) - F (x-j) - (h+d:ℕ)))^4 ≤ (u-d)^4 := by
    have jle : j≤d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have left := mono (Nat.sub_le_sub_left jle x)
    have right := mono (show x-j+(h+d) ≤ x+h+d by omega)
    apply pow_le_pow_left₀ (le_max_left _ _)
    apply max_le (sub_nonneg.mpr du)
    push_cast; linarith
  calc
    _ ≤ ∑ _j ∈ Finset.range (d+1), (u-d)^4 := Finset.sum_le_sum (fun j hj => one j hj)
    _ = _ := by simp

theorem positive_moment_subset (F : ℕ → ℝ) (x h d : ℕ) (hd : d ≤ x/2) :
    (∑ j ∈ Finset.range (d+1), (max 0 (F (x-j+(h+d))-F (x-j)-(h+d:ℕ)))^4) ≤
    ∑ a ∈ Finset.Icc (x/2) (2*x), (max 0 (F (a+(h+d))-F a-(h+d:ℕ)))^4 := by
  let S := (Finset.range (d+1)).image (fun j => x-j)
  let f (a : ℕ) := (max 0 (F (a+(h+d))-F a-(h+d:ℕ)))^4
  have inj : Set.InjOn (fun j => x-j) (↑(Finset.range (d+1)) : Set ℕ) := by
    intro a ha b hb eq
    have a' := Finset.mem_range.mp ha
    have b' := Finset.mem_range.mp hb
    dsimp at eq
    omega
  have sr : S ⊆ Finset.Icc (x/2) (2*x) := by
    intro a ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
    have j' := Finset.mem_range.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have eq : ∑ a ∈ S, f a = ∑ j ∈ Finset.range (d+1), f (x-j) := Finset.sum_image inj
  change (∑ j ∈ Finset.range (d+1), f (x-j)) ≤ ∑ a ∈ Finset.Icc (x/2) (2*x), f a
  rw [←eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg sr (fun _ _ _ => by dsimp [f]; positivity)

theorem log_slack : ∀ᶠ n : ℕ in atTop,
    4096*(log ((n:ℝ)^2))^5 ≤ √(n:ℝ) := by
  have small := (isLittleO_log_rpow_rpow_atTop 5 (by norm_num : (0:ℝ)<1/2)).bound
    (by norm_num : (0:ℝ)<1/131072)
  have pull := Filter.Tendsto.eventually tendsto_natCast_atTop_atTop small
  filter_upwards [pull, eventually_ge_atTop 2] with n hh hn
  change ‖(log (n:ℝ))^(5:ℝ)‖ ≤ _*‖(n:ℝ)^((1:ℝ)/2)‖ at hh
  have np : (0:ℝ)≤n := by positivity
  have lo : 0 ≤ log (n:ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1≤n))
  change ‖(log (n:ℝ))^((5:ℕ):ℝ)‖ ≤ _*‖(n:ℝ)^((1:ℝ)/2)‖ at hh
  rw [Real.rpow_natCast,←Real.sqrt_eq_rpow,Real.norm_of_nonneg (pow_nonneg lo 5),
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hh
  rw [Real.log_pow]
  norm_num1
  linarith only [hh]

theorem moment_budget {Z h L : ℝ} (zp : 0 ≤ Z) (zh : Z ≤ h) (lp : 0<L)
    (slow : 4096*L^5 ≤ √Z) :
    let u := h/L
    let d := ⌊u/256⌋₊
    Z^4*√Z ≤ ((d:ℝ)+1)*(u-d)^4 := by
  let u := h/L
  let d := ⌊u/256⌋₊
  have up : 0 ≤ u := div_nonneg (zp.trans zh) lp.le
  have ds : (d:ℝ) ≤ u/256 := Nat.floor_le (by positivity)
  have df : u/256 ≤ (d:ℝ)+1 := (Nat.lt_floor_add_one (u/256)).le
  have du : u/2 ≤ u-d := by linarith
  have sq := Real.sq_sqrt zp
  have mass : Z^4*√Z ≤ h^5/(4096*L^5) := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ Z^4*√Z*√Z := mul_le_mul_of_nonneg_left slow (by positivity)
      _ = Z^5 := by linear_combination Z^4 * sq
      _ ≤ h^5 := pow_le_pow_left₀ zp zh 5
  apply mass.trans
  calc
    h^5/(4096*L^5) = u/256*(u/2)^4 := by dsimp [u]; ring
    _ ≤ _ := mul_le_mul df (pow_le_pow_left₀ (by positivity) du 4) (by positivity) (by positivity)

/-- A dyadic fourth-moment estimate, in the natural square-root interval
length regime, suffices for strict decrease at all sufficiently large squares. -/
theorem eventually_of_global (h1 : H1)
    (mom : ∀ᶠ n : ℕ in atTop,
      let x := n^2
      let h := 2*n+1
      let d := ⌊((h:ℝ)/Real.log x)/256⌋₊
      (∑ a ∈ Finset.Icc (x/2) (2*x),
        (max 0 (Chebyshev.psi (a+(h+d):ℕ)-Chebyshev.psi a-(h+d:ℕ)))^4) ≤
        (n:ℝ)^4*√(n:ℝ)) :
    ∀ᶠ n : ℕ in atTop, (((n+1)^2).primeCounting:ℚ)/((n:ℚ)+1)^2 <
      ((n^2).primeCounting:ℚ)/(n:ℚ)^2 := by
  filter_upwards [mom,log_slack,eventually_ge_atTop 300000] with n total slow hn
  let x := n^2
  let h := 2*n+1
  let L := Real.log x
  let u := (h:ℝ)/L
  let d := ⌊u/256⌋₊
  have xlo : 4 ≤ x := (Nat.pow_le_pow_left (by omega : 2≤n) 2)
  have L1 : 1 ≤ L := by
    have a := Real.log_le_log (by positivity : (0:ℝ)<2^2)
      (show (2:ℝ)^2 ≤ x by exact_mod_cast xlo)
    rw [Real.log_pow] at a
    dsimp [L]
    norm_num1 at a
    linarith [Real.log_two_gt_d9]
  have lp : 0 < L := by linarith
  have up : 0 ≤ u := div_nonneg (Nat.cast_nonneg _) lp.le
  have ds : (d:ℝ) ≤ u/256 := Nat.floor_le (by positivity)
  have uh : u ≤ (h:ℝ) := div_le_self (Nat.cast_nonneg _) L1
  have dh : d ≤ h := by exact_mod_cast (by linarith : (d:ℝ) ≤ h)
  have half : h ≤ x/2 := by
    have w := Nat.mul_le_mul_right n (by omega : 6≤n)
    dsimp [x,h]; rw [pow_two]; omega
  apply eventual_step h1 n (by omega)
  have loc := positive_moment_subset (fun a : ℕ => Chebyshev.psi a) x h d (dh.trans half)
  have slow' : 4096*L^5 ≤ √(n:ℝ) := by simpa only [L,x,Nat.cast_pow] using slow
  have nh : n ≤ h := by dsimp [h]; omega
  have simple := moment_budget (by positivity : (0:ℝ)≤n) (show (n:ℝ)≤h by exact_mod_cast nh) lp slow'
  have e := slack_ge (Nat.cast_nonneg h) lp
  apply (loc.trans (total.trans simple)).trans
  have dd : (d:ℝ) ≤ u := ds.trans (by linarith)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr dd) (sub_le_sub_right e _) 4)
    (by positivity)

theorem main : H1 → H2 → OMA.R_OeisA38098_conjecture2_R1.H2 := by
  intro h1 h2 n hn
  exact square_decrease h1 h2 n hn

end OMA.R_OeisA38098_conjecture2_R1_H2_R1
