import OMAReductions.R_Erdos312_erdos_312_R1_H1_R1

/-!
# Bounded copies of two unit fractions, with an optional third denominator

Near pq the two-coin Frobenius theorem represents pq−t as iq+jp. On a window
of at most min(p,q) consecutive offsets t, both digit projections are injective.
If we can spend only a copies of 1/p and b copies of 1/q, at most
(p−1−a)+(q−1−b) offsets are lost, even when the candidate set has holes.
For an available third denominator r, round t r/(pq) down. This leaves exactly
(t r mod pq)/(pqr) missing. Taking r=1 recovers the two-denominator test.

The first step proves the digit-counting assertion for arbitrary coprime p,q.
The remaining step concerns dense stable prime multisets for which every window
fails the stated test at the requested exponential accuracy.
-/

open Finset

namespace OMA.R_Erdos312_erdos_312_R1_H1_R1_H2_R1

private theorem three_terms {p q r i j k : ℕ} (A : Multiset ℕ)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hi : i ≤ A.count p) (hj : j ≤ A.count q) (hk : k ≤ A.count r) :
    Multiset.replicate i p + Multiset.replicate j q + Multiset.replicate k r ≤ A := by
  apply Multiset.le_iff_count.mpr
  intro z
  by_cases hp : p=z
  · subst z;simpa [Multiset.count_replicate,hpq.symm,hpr.symm] using hi
  by_cases hq : q=z
  · subst z;simpa [Multiset.count_replicate,hpq,hqr.symm] using hj
  by_cases hr : r=z
  · subst z;simpa [Multiset.count_replicate,hpr,hqr] using hk
  simp [Multiset.count_replicate,hp,hq,hr]

/-- The coefficient caps cannot obstruct every numerator in the window. -/
def H1 : Prop :=
  ∀ {p q a b h L : ℕ}, 1 < p → 1 < q → p.Coprime q →
    a < p → b < q → L ≤ p → L ≤ q → h+L < p+q →
    ∀ T : Finset ℕ, (∀ t ∈ T, h < t ∧ t ≤ h+L) →
    (p-1-a)+(q-1-b) < T.card →
    ∃ t ∈ T, ∃ i ≤ a, ∃ j ≤ b, i*q+j*p+t=p*q

/-- The target restricted to multisets for which no rounded two-coin window
certifies the required accuracy. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ K : ℝ, 1 < K → ∀ A : Multiset ℕ,
    (∀ p ∈ A, Nat.Prime p) →
    (∀ n ∈ A, ∀ p : ℕ, Nat.Prime p → p ∣ n → A.count n < p) →
    (∀ p ∈ A, p < (A.count p)^2) →
    K < (A.map (fun n : ℕ => (n : ℝ)⁻¹)).sum →
    (∀ p ∈ A, ∀ q ∈ A, p ≠ q → ∀ r : ℕ, (r=1 ∨ r ∈ A) → 0 < r → p ≠ r → q ≠ r →
      ∀ h L : ℕ, L ≤ p → L ≤ q → h+L < p+q →
      let T := (Finset.Ioc h (h+L)).filter fun t =>
        t*r/(p*q) ≤ A.count r ∧
        ((t*r%(p*q) : ℕ) : ℝ) < Real.exp (-(c*K))*((p*q*r : ℕ) : ℝ)
      T.card ≤ (p-1-A.count p)+(q-1-A.count q)) →
    ∃ S ≤ A, 1-Real.exp (-(c*K)) < (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ∧
      (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ 1

/-- Compute the exact residual after choosing the two digits and rounding with r. -/
theorem rounded_deficit {p q r t i j : ℕ} (hp : 0<p) (hq : 0<q) (hr : 0<r)
    (he : i*q+j*p+t=p*q) :
    let k := t*r/(p*q)
    (1-((i:ℝ)*(p:ℝ)⁻¹+(j:ℝ)*(q:ℝ)⁻¹+(k:ℝ)*(r:ℝ)⁻¹)) *
      ((p*q*r : ℕ) : ℝ) = ((t*r%(p*q) : ℕ) : ℝ) := by
  intro k
  have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hr' : (r:ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hh : (i:ℝ)*q+j*p+t=(p:ℝ)*q := by exact_mod_cast he
  have hd : ((t*r%(p*q) : ℕ) : ℝ) + ((p:ℝ)*q)*k = (t:ℝ)*r := by
    exact_mod_cast Nat.mod_add_div (t*r) (p*q)
  push_cast
  calc
    _ = (p:ℝ)*q*r - (i*q+j*p)*r - p*q*k := by field_simp;ring
    _ = _ := by linear_combination -(r:ℝ)*hh - hd

/-- A full interval of length D gives an explicit two-denominator error bound D/(pq),
where D is one plus the total number of unavailable digits. -/
theorem pair_bound (hit : H1) {p q a b : ℕ}
    (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q) (ha : a < p) (hb : b < q) :
    let D := (p-1-a)+(q-1-b)+1
    D ≤ min p q → ∃ i ≤ a, ∃ j ≤ b, ∃ t ∈ Finset.Icc 1 D, i*q+j*p+t=p*q := by
  intro D hD
  have hl := le_min_iff.mp hD
  obtain ⟨t,ht,i,hi,j,hj,he⟩ := hit hp hq hc ha hb (h := 0) hl.1 hl.2 (by omega)
    (Finset.Icc 1 D) (by intro z hz;have := Finset.mem_Icc.mp hz;omega)
    (by rw [Nat.card_Icc];dsimp [D];omega)
  exact ⟨i,hi,j,hj,t,ht,he⟩

/-- The auxiliary denominator can improve the precision beyond any pair in the
same support. Here one copy each of 1/3 and 1/5 and six copies of 1/13 suffice. -/
theorem sample_three : (1:ℝ)/3 + 1/5 + 6/13 = 1 - 1/195 := by norm_num

theorem main : H1 → H2 → OMA.R_Erdos312_erdos_312_R1_H1_R1.H2 := by
  intro hit residual
  obtain ⟨c,hc,rest⟩ := residual
  refine ⟨c,hc,?_⟩
  intro K hK A hprime hstable hdense hmass
  by_contra fail
  apply fail (rest K hK A hprime hstable hdense hmass ?_)
  intro p hp q hq hpq r _ hr hpr hqr h L hLp hLq hmax T
  by_contra! large
  have pp := hprime p hp
  have pq := hprime q hq
  have hap := hstable p hp p pp (dvd_refl _)
  have haq := hstable q hq q pq (dvd_refl _)
  have hcop := (Nat.coprime_primes pp pq).mpr hpq
  obtain ⟨t,ht,i,hi,j,hj,he⟩ := hit pp.one_lt pq.one_lt hcop hap haq hLp hLq hmax T
    (fun t ht => Finset.mem_Ioc.mp (Finset.mem_filter.mp ht).1) large
  obtain ⟨hk,hsmall⟩ := (Finset.mem_filter.mp ht).2
  let k := t*r/(p*q)
  let S := Multiset.replicate i p + Multiset.replicate j q + Multiset.replicate k r
  apply fail
  refine ⟨S, three_terms A hpq hpr hqr hi hj hk, ?_⟩
  have hs : (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum =
      (i:ℝ)*(p:ℝ)⁻¹+(j:ℝ)*(q:ℝ)⁻¹+(k:ℝ)*(r:ℝ)⁻¹ := by
    simp [S,Multiset.map_replicate,nsmul_eq_mul]
  have eq := rounded_deficit (t := t) pp.pos pq.pos hr he
  have hpos : (0:ℝ) < ((p*q*r : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (Nat.mul_pos pp.pos pq.pos) hr
  rw [hs]
  change (1-_) * ((p*q*r : ℕ) : ℝ) = _ at eq
  rw [←eq] at hsmall
  have hlt := lt_of_mul_lt_mul_right hsmall hpos.le
  have hnon := (mul_nonneg_iff_of_pos_right hpos).mp (eq.trans_ge (Nat.cast_nonneg _))
  constructor <;> linarith

end OMA.R_Erdos312_erdos_312_R1_H1_R1_H2_R1
