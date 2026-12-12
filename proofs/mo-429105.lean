import OMAStatements.S_mo_429105
import Mathlib

/-!
# Detecting a large-modulus progression with a small torsion field

Use a squared geometric sum as a nonnegative kernel, in real coordinates.
If b is invertible modulo q, choose hb = 1 + kq. For an order N(p)
congruent to a mod b, the phase in turns

  h (N(p)−a)/q − (p−a)/(bq)

is an integer plus (N(p)−p)/(bq). Hasse controls the remainder. If q
divides b, use h=1 and drop the correction. Differences of distinct
kernel frequencies are nonzero modulo q, and their twists have
absolute value at most 1/b. Choose the kernel length first, then
an auxiliary prime, and only then let the prime bound tend to infinity.
-/

namespace HasseFilter
open OMA.S_mo_429105 Filter Real Finset
noncomputable section

def kernel (m : ℕ) (x : ℝ) :=
  ∑ i ∈ range m, ∑ j ∈ range m, cos ((i:ℝ)*x-j*x)

lemma positive (m : ℕ) (x : ℝ) : 0 ≤ kernel m x := by
  let c := ∑ i ∈ range m, cos ((i:ℝ)*x)
  let s := ∑ i ∈ range m, sin ((i:ℝ)*x)
  have eq : kernel m x = c^2 + s^2 := by
    simp only [kernel,cos_sub,sum_add_distrib,←mul_sum,←sum_mul,sq,c,s]
  rw [eq]
  positivity

lemma distance {m i j : ℕ} (hi : i < m) (hj : j < m) :
    |(i:ℝ)-j| < m := by
  have u : (i:ℝ) < m := by exact_mod_cast hi
  have v : (j:ℝ) < m := by exact_mod_cast hj
  rw [abs_lt]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) j]

lemma large {m : ℕ} {z : ℤ} {v : ℝ} (small : 6*(m:ℝ)*|v| ≤ 1) :
    (m:ℝ)^2 / 2 ≤ kernel m (2*π*((z:ℝ)+v)) := by
  have u (i : ℕ) (hi : i ∈ range m) (j : ℕ) (hj : j ∈ range m) :
      1/2 ≤ cos (i*(2*π*((z:ℝ)+v))-j*(2*π*((z:ℝ)+v))) := by
    rw [show (i:ℝ)*(2*π*((z:ℝ)+v))-j*(2*π*((z:ℝ)+v)) =
        2*π*((i:ℝ)-j)*v + (((i:ℤ)-j)*z:ℤ)*(2*π) by push_cast;ring,
        cos_add_int_mul_two_pi,←cos_abs,←cos_pi_div_three]
    apply cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos])
    rw [abs_mul,abs_mul,abs_of_pos two_pi_pos]
    have h := mul_le_mul_of_nonneg_right (distance (mem_range.mp hi) (mem_range.mp hj)).le
      (abs_nonneg v)
    have f : |(i:ℝ)-j| * |v| ≤ 1/6 := by linarith
    linarith [mul_le_mul_of_nonneg_left f pi_pos.le]
  have e : (m:ℝ)^2/2 = ∑ _i ∈ range m, ∑ _j ∈ range m, (1:ℝ)/2 := by
    simp only [sum_const,card_range,nsmul_eq_mul];ring
  rw [e]
  exact sum_le_sum fun i hi => sum_le_sum (u i hi)

lemma sum_bound (m : ℕ) (P : Finset ℕ) (f : ℕ → ℝ) {E : ℝ} (hE : 0 ≤ E)
    (off : ∀ i ∈ range m, ∀ j ∈ range m, i ≠ j →
      ∑ p ∈ P, cos ((i:ℝ)*f p-j*f p) ≤ E) :
    ∑ p ∈ P, kernel m (f p) ≤ (m:ℝ)*(P.card + (m:ℝ)*E) := by
  unfold kernel
  rw [sum_comm]
  apply le_trans (b:=∑ _i ∈ range m, ((P.card:ℝ)+m*E))
  · apply sum_le_sum
    intro i hi
    rw [sum_comm]
    calc
      _ ≤ ∑ j ∈ range m, ((if i=j then (P.card:ℝ) else 0) + E) := by
        apply sum_le_sum
        intro j hj
        by_cases u : i = j
        · subst j
          simpa using hE
        rw [if_neg u,zero_add]
        exact off i hi j hj u
      _ = _ := by simp [sum_add_distrib,hi]
  simp [mul_add]
end
end HasseFilter

namespace HasseFilter
open OMA.S_mo_429105 Real Finset
noncomputable section

lemma multiplier (b : ℕ) {q : ℕ} (hp : q.Prime) :
    ∃ h d k : ℤ, |(d:ℝ)| ≤ 1 ∧ h * (b:ℤ) = d + q*k ∧ ¬(q:ℤ) ∣ h := by
  by_cases hb : q ∣ b
  · obtain ⟨k,u⟩ := hb
    exact ⟨1,0,k,by simp,by simp [u],fun e => hp.not_dvd_one (by exact_mod_cast e)⟩
  have c := (hp.coprime_iff_not_dvd.mpr hb).symm
  have w := Nat.gcd_eq_gcd_ab b q
  rw [c.gcd_eq_one,Nat.cast_one] at w
  refine ⟨Nat.gcdA b q,1,-Nat.gcdB b q,by simp,by linarith,?_⟩
  intro h
  have d : (q:ℤ) ∣ 1 := by rw [w];exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_right _ _)
  exact hp.not_dvd_one (by exact_mod_cast d)

lemma off_dvd {i j m q : ℕ} (hi : i < m) (hj : j < m) (hm : m ≤ q) (ne : i ≠ j)
    (hp : q.Prime) {h : ℤ} (hh : ¬ (q:ℤ) ∣ h) : ¬(q:ℤ) ∣ ((i:ℤ)-j)*h := by
  intro e
  have p := Nat.prime_iff_prime_int.mp hp
  have u := (p.dvd_or_dvd e).resolve_right hh
  have t := Int.natCast_dvd.mp u
  have v := Nat.le_of_dvd (by omega : 0<((i:ℤ)-j).natAbs) t
  omega

def phase (N : ℕ → ℕ) (a b q : ℕ) (h d : ℤ) (p : ℕ) :=
  2*π*((h:ℝ)*(N p-a)/q - d*(p-a)/((b:ℝ)*q))

lemma close {a b q p : ℕ} {N : ℕ → ℕ} (hb : 0 < b) (hq : 0 < q) {h d k : ℤ}
    (eq : h*(b:ℤ)=d+q*k) (hit : a ≡ N p [MOD b]) :
    ∃ z : ℤ, phase N a b q h d p =
      2*π*((z:ℝ)+d*(N p-p)/((b:ℝ)*q)) := by
  obtain ⟨u,v⟩ := Nat.modEq_iff_dvd.mp hit
  have ar : (h:ℝ)*b=d+q*k := by exact_mod_cast eq
  have br : (N p:ℝ)-a=b*u := by exact_mod_cast v
  refine ⟨k*u,?_⟩
  rw [phase,br,Int.cast_mul]
  congr 1
  field_simp
  linear_combination (b:ℝ)*u*ar - d*br

end
end HasseFilter

namespace HasseFilter
open OMA.S_mo_429105 Filter Real Finset
noncomputable section

lemma estimate (P : Finset ℕ) (N : ℕ → ℕ) (a b q m : ℕ) (W E : ℝ)
    (hb : 0 < b) (hp : q.Prime) (hm : 0 < m) (mq : m ≤ q)
    (_hW : 0 ≤ W) (hE : 0 ≤ E)
    (size : 6*(m:ℝ)*W ≤ (b:ℝ)*q) (hasse : ∀ p ∈ P, |(N p:ℝ)-p| ≤ W)
    (hyp : fourier P N q (1/(b:ℝ)) E) :
    ((targets P N a b).card:ℝ) ≤ 2*((P.card:ℝ)/m + E) := by
  obtain ⟨h,d,k,hd,eq,hh⟩ := multiplier b hp
  have hq := hp.pos
  let f := phase N a b q h d
  have upper : ∑ p ∈ P, kernel m (f p) ≤ (m:ℝ)*(P.card + (m:ℝ)*E) := by
    apply sum_bound _ _ _ hE
    intro i hi j hj ne
    let t := ((i:ℤ)-j)*h
    let β := -((i:ℝ)-j)*d/((b:ℝ)*q)
    let θ := -(t:ℝ)*a/q - β*a
    have lt : |β| ≤ 1/(b:ℝ) := by
      unfold β
      rw [abs_div,abs_mul,abs_neg,
        abs_of_pos (by positivity : (0:ℝ)<b*q)]
      have u := (distance (mem_range.mp hi) (mem_range.mp hj)).le.trans
        (show (m:ℝ) ≤ q by exact_mod_cast mq)
      have v := mul_le_mul u hd (abs_nonneg _) (Nat.cast_nonneg _)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [mul_le_mul_of_nonneg_left v (show (0:ℝ) ≤ b by positivity)]
    have off : ¬(q:ℤ) ∣ t := off_dvd (mem_range.mp hi) (mem_range.mp hj) mq ne hp hh
    apply le_trans _ (hyp t off β θ lt)
    apply le_of_eq
    apply sum_congr rfl
    intro p _
    unfold f phase θ β t
    push_cast
    congr 1
    ring
  have lower (p : ℕ) (u : p ∈ targets P N a b) :
      (m:ℝ)^2/2 ≤ kernel m (f p) := by
    obtain ⟨pp,hit⟩ := mem_filter.mp u
    obtain ⟨z,hz⟩ := close hb hq eq hit
    unfold f
    rw [hz]
    apply large
    rw [abs_div,abs_mul,abs_of_pos (by positivity : (0:ℝ)<b*q),
      ←mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
    have w := mul_le_mul hd (hasse p pp) (abs_nonneg _) zero_le_one
    rw [one_mul] at w
    exact (mul_le_mul_of_nonneg_left w (by positivity)).trans size
  have s := (sum_le_sum lower).trans ((sum_le_sum_of_subset_of_nonneg
    (show targets P N a b ⊆ P from filter_subset _ _) (fun p _ _ => positive m (f p))).trans upper)
  rw [sum_const,nsmul_eq_mul] at s
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (m:ℝ)^2 by positivity)
  rw [mul_assoc (2:ℝ),add_mul,show (P.card:ℝ)/m*(m:ℝ)^2=P.card*m by field_simp]
  linarith
end
end HasseFilter

open OMA.S_mo_429105 HasseFilter Filter Real

theorem OMA.solution : type_of% @OMA.S_mo_429105.main := by
  refine ⟨estimate,?_⟩
  intro P N hasse canc c ε cp ep
  obtain ⟨m,u⟩ := exists_nat_gt (4/ε)
  have pos := lt_trans (show 0 < 4/ε by positivity) u
  have mp := Nat.cast_pos.mp pos
  have sm : 1/(m:ℝ) ≤ ε/4 := by
    rw [div_le_iff₀ pos]
    linarith [(div_lt_iff₀ ep).mp u]
  obtain ⟨k,v⟩ := exists_nat_gt (18*(m:ℝ)/c)
  obtain ⟨q,hq,prime,uniform⟩ := canc (1/c) (ε/4) (by positivity) (by positivity) (max m k)
  have mq : m ≤ q := (le_max_left _ _).trans hq
  have qq : 18*(m:ℝ) ≤ q*c := by
    apply (div_le_iff₀ cp).mp
    exact v.le.trans (by exact_mod_cast (le_max_right m k).trans hq)
  filter_upwards [uniform,eventually_gt_atTop 0] with X hx xp
  intro a b large
  have xp' : 0 < √X := by positivity
  have bp : (0:ℝ) < b := (mul_pos cp xp').trans_le large
  have twist : fourier (P X) N q (1/(b:ℝ)) (ε/4*(P X).card) := by
    intro t ht β θ hβ
    apply hx t ht β θ
    refine hβ.trans ?_
    field_simp;linarith
  have scale : 6*(m:ℝ)*(3*√X) ≤ b*(q:ℝ) := by
    linarith [mul_le_mul_of_nonneg_right qq xp'.le,
      mul_le_mul_of_nonneg_right large (Nat.cast_nonneg (α:=ℝ) q)]
  have bnd := estimate _ _ a b q m _ _ (Nat.cast_pos.mp bp) prime mp mq
    (by positivity) (by positivity) scale (hasse X) twist
  refine bnd.trans ?_
  have z := mul_le_mul_of_nonneg_left sm (Nat.cast_nonneg (α:=ℝ) (P X).card)
  rw [←mul_div_assoc,mul_one] at z
  linarith
