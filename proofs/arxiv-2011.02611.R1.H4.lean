import OMAReductions.R_arxiv_2011_02611_R1

-- Credit: @JohannesDav

/-- The distance from an integer to the closest odd multiple of a positive integer. -/
def oddDistance (t x : ℤ) : ℤ := |x % (2 * t) - t|

theorem q1 (t x j : ℤ) (ht : 0 < t) :
    oddDistance t x ≤ |t * (2 * j + 1) - x| := by
  let q := x / (2 * t)
  let r := x % (2 * t)
  have hsplit : r + 2 * t * q = x := Int.emod_add_mul_ediv x (2 * t)
  have hr₀ : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hr₁ : r < 2 * t := Int.emod_lt_of_pos _ (by omega)
  change |r - t| ≤ _
  have hd : |r - t| ≤ t := abs_le.mpr (by constructor <;> omega)
  have heq : t * (2 * j + 1) - x = 2 * t * (j - q) + (t - r) := by
    rw [← hsplit]
    ring
  rw [heq]
  rcases lt_trichotomy j q with h | h | h
  · have hmul : 2 * t * (j - q) ≤ 2 * t * (-1) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    exact hd.trans (le_trans (by omega) (neg_le_abs _))
  · subst j
    simp [abs_sub_comm]
  · have hmul : 2 * t * 1 ≤ 2 * t * (j - q) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    exact hd.trans (le_trans (by omega) (le_abs_self _))

/-- Polarization identity for the product of a theta coefficient and a coefficient
of index t. The theta frequency u and charge v are specified without division. -/
theorem q2 (b t m j N L u v e : ℤ)
    (hm : 2 * m = 2 * t + b ^ 2)
    (hu : 2 * u = j * (j + 1)) (hv : 2 * v = b * (2 * j + 1)) :
    2 * t * (4 * m * (N + u + e) - (L + v) ^ 2 + b ^ 2) =
      2 * m * (4 * t * N - L ^ 2) + (t * (2 * j + 1) - b * L) ^ 2 -
        t * (m - 2 * b ^ 2) + 8 * t * m * e := by
  apply Int.eq_of_mul_eq_mul_left (show (2 : ℤ) ≠ 0 by decide)
  linear_combination (2 * L ^ 2 + t * (2 * j + 1) ^ 2) * hm +
    8 * t * m * hu - (t * (2 * v + b * (2 * j + 1)) + 4 * t * L) * hv

/-- A sufficient discriminant bound for every term in the product. -/
theorem q3 (b t m j N L u v e : ℤ)
    (ht : 0 < t) (hm : 2 * m = 2 * t + b ^ 2) (he : 0 ≤ e)
    (hu : 2 * u = j * (j + 1)) (hv : 2 * v = b * (2 * j + 1))
    (hcoeff : t * (m - 2 * b ^ 2) - oddDistance t (b * L) ^ 2 ≤
      2 * m * (4 * t * N - L ^ 2)) :
    -(b ^ 2) ≤ 4 * m * (N + u + e) - (L + v) ^ 2 := by
  have hm₀ : 0 ≤ m := by nlinarith [sq_nonneg b]
  have herr : 0 ≤ 8 * t * m * e := by positivity
  have hs := q1 t (b * L) j ht
  have hsq := pow_le_pow_left₀ (abs_nonneg (b * L % (2 * t) - t)) hs 2
  rw [sq_abs (t * (2 * j + 1) - b * L)] at hsq
  change oddDistance t (b * L) ^ 2 ≤ _ at hsq
  have hid := q2 b t m j N L u v e hm hu hv
  by_contra! h
  have hh : 2 * t * (4 * m * (N + u + e) - (L + v) ^ 2 + b ^ 2) < 0 :=
    mul_neg_of_pos_of_neg (by omega) (by omega)
  omega


/-! Coefficient cancellation for a theta numerator in the torsion sums from Definition 1
of Keller and Quinones. With b = 2d, the numerator has monomials
(-1)^j q^(j(j+1)/2) y^(d(2j+1)). Any scalar eta contribution can be absorbed into ψ. -/

namespace Torsion

private def q4 (j : ℤ) := j*(j+1)/2

private theorem q5 (j : ℤ) : 2*q4 j = j*(j+1) := by
  unfold q4
  have hm : 2 ∣ j*(j+1) := by
    by_cases h : 2 ∣ j
    · exact dvd_mul_of_dvd_left h _
    · apply dvd_mul_of_dvd_right _ _
      omega
  omega

/-- The coefficients of the theta numerator times a Fourier expansion. -/
noncomputable def q6 (d : ℤ) (ψ : ℤ → ℤ → ℂ) (k L : ℤ) : ℂ :=
  ∑' j : ℤ, (if j%2=0 then (1:ℂ) else -1) * ψ (k-q4 j) (L-d*(2*j+1))

private def q7 (d n l : ℤ) (ψ : ℤ → ℤ → ℂ) (p : ℤ × ℤ) : ℂ :=
  (if p.2%2=0 then (1:ℂ) else -1) *
    ψ (n*p.1-q4 p.2) (l-2*d*p.1-d*(2*p.2+1))

private def q8 (n : ℤ) : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (p.1+2*p.2+2*n+1,-2*n-1-p.2)
  invFun p := (p.1+2*p.2+2*n+1,-2*n-1-p.2)
  left_inv := by rintro ⟨r,j⟩; dsimp; congr 1 <;> ring
  right_inv := by rintro ⟨r,j⟩; dsimp; congr 1 <;> ring

private theorem q9 (d n l : ℤ) (ψ : ℤ → ℤ → ℂ) (p : ℤ × ℤ) :
    q7 d n l ψ (q8 n p) = -q7 d n l ψ p := by
  rcases p with ⟨r,j⟩
  simp only [q7,q8,Equiv.coe_fn_mk]
  have ht : n*(r+2*j+2*n+1)-q4 (-2*n-1-j) = n*r-q4 j := by
    nlinarith only [q5 j,q5 (-2*n-1-j)]
  rw [ht]
  have hl : l-2*d*(r+2*j+2*n+1)-d*(2*(-2*n-1-j)+1) =
      l-2*d*r-d*(2*j+1) := by ring
  rw [hl]
  change (if (-2*n-1-j)%2=0 then (1:ℂ) else -1) * _ = -((if j%2=0 then (1:ℂ) else -1) * _)
  by_cases hj : j%2=0
  · have hp : (-2*n-1-j)%2 ≠ 0 := by omega
    rw [if_neg hp, if_pos hj]
    ring
  · have hp : (-2*n-1-j)%2 = 0 := by omega
    rw [if_pos hp, if_neg hj]
    ring

/-- Finite support suffices to reorder and cancel the entire sum, including n = 0
and negative values of either Fourier index. -/
theorem q10 (d n l : ℤ) (ψ : ℤ → ℤ → ℂ)
    (hf : (Function.support (fun p : ℤ × ℤ =>
      (if p.2%2=0 then (1:ℂ) else -1) *
        ψ (n*p.1-q4 p.2) (l-2*d*p.1-d*(2*p.2+1)))).Finite) :
    HasSum (fun r : ℤ => q6 d ψ (n*r) (l-2*d*r)) 0 := by
  let f := q7 d n l ψ
  have hs : Summable f := summable_of_hasFiniteSupport hf
  have he : ∑' p, f p = -∑' p, f p := by
    calc
      _ = ∑' p, f (q8 n p) := ((q8 n).tsum_eq f).symm
      _ = ∑' p, -f p := tsum_congr (q9 d n l ψ)
      _ = _ := tsum_neg
  have hz : ∑' p, f p = 0 := by linear_combination he/2
  have H := hs.hasSum.prod_fiberwise (fun r => (hs.prod_factor r).hasSum)
  rw [hz] at H
  exact H

/-- A positive-index polarity bound on ψ supplies finite support on every torsion line.
After an injective affine change of variables the bound is an ellipse. -/
theorem q11 (d m P : ℤ) (hd : 0 < d) (hm : 0 < m)
    (ψ : ℤ → ℤ → ℂ) (hψ : ∀ k L, ψ k L ≠ 0 → L^2-4*m*k ≤ P)
    (n l : ℤ) : HasSum (fun r : ℤ => q6 d ψ (n*r) (l-2*d*r)) 0 := by
  apply q10
  let A := d*(l-d)+m*n
  let B := 2*d^2*P+2*A^2+m*d^2*(2*n+1)^2-2*d^2*(l-d)^2
  let F (p : ℤ × ℤ) : ℤ × ℤ := (2*d^2*(p.1+p.2)-A,2*p.2+2*n+1)
  have hdd : 0 < 2*d^2 := by positivity
  have inj : Function.Injective F := by
    rintro ⟨r,j⟩ ⟨s,k⟩ h
    obtain ⟨h₁,h₂⟩ := Prod.ext_iff.mp h
    change 2*d^2*(r+j)-A = 2*d^2*(s+k)-A at h₁
    change 2*j+2*n+1 = 2*k+2*n+1 at h₂
    have hj : j=k := by omega
    subst k
    have he : 2*d^2*(r+j) = 2*d^2*(s+j) := by omega
    have hrs := mul_left_cancel₀ hdd.ne' he
    congr 1; omega
  have finiteBox : ((Set.Icc (-B) B) ×ˢ (Set.Icc (-B) B)).Finite :=
    (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  apply (finiteBox.preimage inj.injOn).subset
  rintro ⟨r,j⟩ hp
  have hp' : ψ (n*r-q4 j) (l-2*d*r-d*(2*j+1)) ≠ 0 := by
    intro hz
    exact hp (by simp [hz])
  have H := mul_le_mul_of_nonneg_left (hψ _ _ hp') hdd.le
  let X := 2*d^2*(r+j)-A
  let W := 2*j+2*n+1
  have id : 2*X^2+m*d^2*W^2 =
      2*d^2*((l-2*d*r-d*(2*j+1))^2-4*m*(n*r-q4 j))+
       2*A^2+m*d^2*(2*n+1)^2-2*d^2*(l-d)^2 := by
    dsimp only [X,W,A]
    linear_combination (-4*m*d^2)*(q5 j)
  have hL : 2*X^2+m*d^2*W^2 ≤ B := by dsimp only [B]; omega
  have hm1 : 1 ≤ m*d^2 := by
    have : 0 < m*d^2 := by positivity
    omega
  have hW : W^2 ≤ m*d^2*W^2 := by simpa using mul_le_mul_of_nonneg_right hm1 (sq_nonneg W)
  change (-B ≤ X ∧ X ≤ B) ∧ -B ≤ W ∧ W ≤ B
  have box : ∀ t : ℤ, t^2 ≤ B → -B ≤ t ∧ t ≤ B := by
    intro t ht
    rcases le_or_gt 0 t with h|h
    · rcases eq_or_lt_of_le h with h|h
      · subst t; simp_all
      · have := mul_nonneg h.le (show 0 ≤ t-1 by omega)
        constructor <;> nlinarith
    · have := mul_nonneg (show 0 ≤ -t by omega) (show 0 ≤ -t-1 by omega)
      constructor <;> nlinarith
  exact ⟨box X (by nlinarith [sq_nonneg W,sq_nonneg X]),
    box W (by nlinarith [sq_nonneg X])⟩

/-- Any scalar power series in nonnegative degrees (in particular the normalized
eta denominator) preserves an upper bound on polarity under convolution. -/
noncomputable def q12 (a : ℕ → ℂ) (ψ : ℤ → ℤ → ℂ) (k L : ℤ) : ℂ :=
  ∑ e ∈ Finset.range (k.toNat+1), a e * ψ (k-e) L

theorem q13 (m P : ℤ) (hm : 0 ≤ m) (a : ℕ → ℂ)
    (ψ : ℤ → ℤ → ℂ) (hψ : ∀ k L, ψ k L ≠ 0 → L^2-4*m*k ≤ P)
    {k L : ℤ} (h : q12 a ψ k L ≠ 0) : L^2-4*m*k ≤ P := by
  by_contra! hp
  apply h
  apply Finset.sum_eq_zero
  intro e _
  have he : 0 ≤ (e:ℤ) := by positivity
  have hz : ψ (k-e) L = 0 := by
    by_contra hne
    nlinarith only [hψ _ _ hne,mul_nonneg hm he,hp]
  simp [hz]

end Torsion

namespace Torsion

private theorem q14 (m d t : ℤ) (hd : 0 < d) (ht : 0 < t) (hm : 0 < m)
    (f : ℤ → ℤ → ℂ)
    (h : ∀ N L, f N L ≠ 0 → t*(m-2*(2*d)^2)-oddDistance t (2*d*L)^2 ≤
      2*m*(4*t*N-L^2)) :
    ∀ N L, f N L ≠ 0 → L^2-4*t*N ≤ t^2+2*t*(2*d)^2 := by
  intro N L hz
  have hdL : oddDistance t (2*d*L) ≤ t := by
    unfold oddDistance
    have h1 := Int.emod_nonneg (2*d*L) (show 2*t ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos (2*d*L) (show 0 < 2*t by omega)
    exact abs_le.mpr (by constructor <;> omega)
  have hdSq := pow_le_pow_left₀ (abs_nonneg _) hdL 2
  by_contra! hp
  have hnn : 0 ≤ t^2+2*t*(2*d)^2 := by positivity
  have hpos : 0 < L^2-4*t*N := by omega
  nlinarith only [h N L hz,hdSq,hp,mul_nonneg ht.le hm.le,
    mul_nonneg (show 0 ≤ 2*m-1 by omega) hpos.le]

private theorem q15 (m d t : ℤ) (ht : 0 < t)
    (hm : 2*m=2*t+(2*d)^2) (a : ℕ → ℂ) (f : ℤ → ℤ → ℂ)
    (h : ∀ N L, f N L ≠ 0 → t*(m-2*(2*d)^2)-oddDistance t (2*d*L)^2 ≤
      2*m*(4*t*N-L^2)) (N L : ℤ)
    (hz : q6 d (q12 a f) N L ≠ 0) : L^2-4*m*N ≤ (2*d)^2 := by
  by_contra! hp
  apply hz
  unfold q6
  refine (tsum_congr (g := fun _ : ℤ => (0:ℂ)) ?_).trans (by simp)
  intro j
  suffices he : q12 a f (N-q4 j) (L-d*(2*j+1)) = 0 by rw [he,mul_zero]
  apply Finset.sum_eq_zero
  intro e _
  suffices he : f (N-q4 j-e) (L-d*(2*j+1)) = 0 by rw [he,mul_zero]
  by_contra hne
  have hu := q5 j
  have hv : 2*(d*(2*j+1)) = (2*d)*(2*j+1) := by ring
  have hb := q3 (2*d) t m j (N-q4 j-e) (L-d*(2*j+1)) _ _ e ht hm
    (by exact_mod_cast Nat.zero_le e) hu hv (h _ _ hne)
  rw [show N-q4 j-(e:ℤ)+q4 j+e=N by ring,sub_add_cancel] at hb
  omega

end Torsion

open Torsion OMA.R_arxiv_2011_02611_R1 in
theorem OMA.solution : OMA.R_arxiv_2011_02611_R1.H4 := by
  dsimp only [H4]
  intro m d t a f hd ht hmt hf
  have hd' : 0 < (d:ℤ) := by exact_mod_cast hd
  have ht' : 0 < (t:ℤ) := by exact_mod_cast (show 0 < t by omega)
  have hm' : 0 < (m:ℤ) := by exact_mod_cast (show 0 < m by omega)
  have hm : 2*(m:ℤ) = 2*(t:ℤ)+(2*(d:ℤ))^2 := by
    rw [hmt]; push_cast; ring
  have hb := q14 m d t hd' ht' hm' f hf
  exact ⟨q15 m d t ht' hm a f hf,
    q11 d t _ hd' ht' (q12 a f)
      (fun _ _ h => q13 _ _ ht'.le a f hb h)⟩
