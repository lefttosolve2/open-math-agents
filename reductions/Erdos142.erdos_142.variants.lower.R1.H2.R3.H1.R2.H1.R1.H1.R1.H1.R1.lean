import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R1
import Mathlib
/-!
A large count of pairs at positive gaps divisible by q gives a 5/4 density
increment on a full residue class. We keep the true length and both endpoints
when q does not divide N. The remaining analytic input bounds the length of
a four-term-progression-free set when these pair counts are small at every
modulus compatible with the allowed length loss.
-/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R1_H1_R1

open Finset Real

/-- Count ordered collisions by signed difference in each residue class. -/
def H1 : Prop :=
  ∀ (N q : ℕ) (A : Finset ℕ), 0 < q → A ⊆ Icc 1 N →
    ∑ r ∈ range q, (A.filter (fun x => (x-1)%q = r)).card^2 =
      A.card + 2 * ∑ j ∈ Icc 1 (N/q), (A.filter (fun x => x+j*q ∈ A)).card

/-- At all affordable moduli the positive-gap counts lie below the threshold
for a 5/4 density increment. Bound the ambient length in this remaining regime. -/
def H2 : Prop :=
  ∃ (C₀ C : ℝ) (B : ℕ), 1 ≤ C₀ ∧ 0 < C ∧ 1 ≤ B ∧
    ∀ N : ℕ, 2 ≤ N → ∀ A : Finset ℕ, A ⊆ Icc 1 N →
      (A : Set ℕ).IsAPOfLengthFree 4 → 0 < A.card →
      let α : ℝ := (A.card : ℝ) / N
      α ≤ 1/2 →
      (∀ q : ℕ, 2 ≤ q → 5*q ≤ N → (2*q : ℝ) ≤ exp (C * (log (2/α))^B) →
        2*q*(A.card + 2*∑ j ∈ Icc 1 (N/q), (A.filter (fun x => x+j*q ∈ A)).card)
          < 3*A.card^2) →
      (N : ℝ) ≤ C₀ * exp (C * (log (2/α))^B)

/-- Using the zero-based residue of x-1 makes the first entry of row r equal to r+1. -/
theorem row_card {N q r : ℕ} (hq : 0 < q) (hr : r < q) (hqN : q ≤ N)
    {A : Finset ℕ} (hA : A ⊆ Icc 1 N) :
    (A.filter (fun x => (x-1)%q = r)).card =
    ((Icc 1 ((N-1-r)/q+1)).filter (fun i => r+1+(i-1)*q ∈ A)).card := by
  classical
  apply Finset.card_bij (fun x _ => (x-1)/q+1)
  · intro x hx
    obtain ⟨hxA,hm⟩ := mem_filter.mp hx
    obtain ⟨hx1,hxN⟩ := mem_Icc.mp (hA hxA)
    have hdiv := Nat.mod_add_div (x-1) q
    rw [hm, Nat.mul_comm q] at hdiv
    have hmul : ((x-1)/q)*q ≤ N-1-r := by omega
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨Nat.le_add_left 1 _, Nat.add_le_add_right ((Nat.le_div_iff_mul_le hq).mpr hmul) 1⟩, ?_⟩
    simpa [show r+1+((x-1)/q)*q = x by omega] using hxA
  · intro x hx y hy he
    obtain ⟨hxA,hx'⟩ := mem_filter.mp hx
    obtain ⟨hyA,hy'⟩ := mem_filter.mp hy
    have hx1 := (mem_Icc.mp (hA hxA)).1
    have hy1 := (mem_Icc.mp (hA hyA)).1
    have hxy : (x-1)/q = (y-1)/q := by omega
    have dx := Nat.mod_add_div (x-1) q
    have dy := Nat.mod_add_div (y-1) q
    rw [hx',hxy] at dx
    rw [hy'] at dy
    omega
  · intro i hi
    obtain ⟨hiI,hiA⟩ := mem_filter.mp hi
    have hi1 := (mem_Icc.mp hiI).1
    let x := r+1+(i-1)*q
    have hx : x-1 = r + (i-1)*q := by dsimp [x]; omega
    refine ⟨x, mem_filter.mpr ⟨hiA,?_⟩, ?_⟩
    · rw [hx, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
    · rw [hx,Nat.add_mul_div_right _ _ hq,Nat.div_eq_of_lt hr]
      omega

/-- A large modular collision count forces the exact multiplicative increment
on a complete residue progression, with both endpoints retained. -/
theorem increment_of_collisions {N q : ℕ} (hq : 2 ≤ q) (h5 : 5*q ≤ N)
    {A : Finset ℕ} (hA : A ⊆ Icc 1 N) (hpos : 0 < A.card)
    (henergy : 3*A.card^2 ≤ 2*q*∑ r ∈ range q, (A.filter (fun x => (x-1)%q=r)).card^2) :
    ∃ a M : ℕ, 2 ≤ M ∧ M < N ∧ N ≤ 2*q*M ∧
      (∀ i ∈ Icc 1 M, a+(i-1)*q ∈ Icc 1 N) ∧
      (5:ℝ)/4*((A.card:ℝ)/N)*M ≤
        (((Icc 1 M).filter (fun i => a+(i-1)*q ∈ A)).card : ℝ) := by
  classical
  let w (r:ℕ) := (A.filter (fun x => (x-1)%q = r)).card
  have hq0 : 0 < q := by omega
  have hsum : A.card = ∑ r ∈ range q, w r := card_eq_sum_card_fiberwise
    (f:= fun x : ℕ => (x-1)%q) (fun _ _ => mem_range.mpr (Nat.mod_lt _ hq0))
  obtain ⟨r,hr,hmax⟩ := (range q).exists_max_image w (nonempty_range_iff.mpr hq0.ne')
  have hsq : (∑ j ∈ range q, (w j)^2) ≤ A.card*w r := calc
    _ ≤ ∑ j ∈ range q, w j*w r := sum_le_sum fun j hj => by
      rw [sq]; exact Nat.mul_le_mul_left _ (hmax j hj)
    _ = _ := by rw [← sum_mul,← hsum]
  have hmass : 3*A.card ≤ 2*q*w r := by
    have h := le_trans henergy (Nat.mul_le_mul_left (2*q) hsq)
    have hh : 3*A.card*A.card ≤ 2*q*w r*A.card := by nlinarith only [h]
    exact Nat.le_of_mul_le_mul_right hh hpos
  have hrq := mem_range.mp hr
  let M := (N-1-r)/q+1
  have hlow := Nat.div_mul_le_self (N-1-r) q
  have hupp : N-1-r < (N-1-r)/q*q+q := Nat.lt_div_mul_add hq0
  have hN : N ≤ q*(M+1) := by
    dsimp [M]; rw [Nat.mul_add,Nat.mul_add,Nat.mul_one,Nat.mul_comm q]; omega
  have hMq : q*M ≤ N+q := by
    dsimp [M]; rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm q]; omega
  have hM4 : 4 ≤ M := by
    by_contra! hn
    have h := Nat.mul_le_mul_left q (show M+1 ≤ 4 by omega)
    omega
  have hMN : M < N := by
    have h := Nat.mul_le_mul_right M hq
    omega
  refine ⟨r+1,M,by omega,hMN,?_,?_,?_⟩
  · have h := Nat.mul_le_mul_left q (show M+1 ≤ 2*M by omega)
    nlinarith only [hN,h]
  · intro i hi
    obtain ⟨hi1,hiM⟩ := mem_Icc.mp hi
    have h : (i-1)*q ≤ ((N-1-r)/q)*q := Nat.mul_le_mul_right q (by change i ≤ (N-1-r)/q+1 at hiM; omega)
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · rw [← row_card hq0 hrq (by omega) hA]
    change _ ≤ (w r : ℝ)
    have hn0 : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
    have hq' : (0:ℝ) < q := by exact_mod_cast hq0
    have he : 5 * (q : ℝ) * M ≤ 6 * N := by exact_mod_cast (show 5*q*M≤6*N by nlinarith only [hMq,h5])
    have hm : 3*(A.card:ℝ) ≤ 2*q*w r := by exact_mod_cast hmass
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg A.card),
      mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg N),hq',
      mul_lt_mul_of_pos_left (show 0 < (q:ℝ) from hq') (show 0 < (N:ℝ) from hn0)]

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R1.H1 := by
  rintro hcount ⟨C₀,C,B,hC₀,hC,hB,hflat⟩
  refine ⟨C₀,C,B,hC₀,hC,hB,?_⟩
  intro N hN A hA hfree hpos
  dsimp only
  intro hhalf
  let α : ℝ := (A.card : ℝ) / N
  let L : ℝ := C * (log (2/α))^B
  by_cases hall : ∀ q : ℕ, 2 ≤ q → 5*q ≤ N → (2*q : ℝ) ≤ exp L →
      2*q*(A.card + 2*∑ j ∈ Icc 1 (N/q), (A.filter (fun x => x+j*q ∈ A)).card)
         < 3*A.card^2
  · exact Or.inl (hflat N hN A hA hfree hpos hhalf hall)
  push Not at hall
  obtain ⟨q,hq,hqN,haff,hbig⟩ := hall
  rw [← hcount N q A (by omega) hA] at hbig
  obtain ⟨a,M,hM,hMN,hlen,hends,hdens⟩ := increment_of_collisions hq hqN hA hpos hbig
  right
  refine ⟨a,q,M,by omega,hM,hMN,hends,?_,hdens⟩
  have hreal : (N : ℝ) ≤ (2*q : ℝ)*M := by exact_mod_cast hlen
  have hprod := mul_le_mul_of_nonneg_right haff (Nat.cast_nonneg M : (0:ℝ) ≤ M)
  have hfinal : (N : ℝ) / exp L ≤ M := (div_le_iff₀ (exp_pos L)).mpr (by linarith only [hreal,hprod])
  change (N : ℝ) * exp (-C * (log (2/α))^B) ≤ M
  rwa [show -C * (log (2/α))^B = -L by dsimp [L]; ring, exp_neg,← div_eq_mul_inv]

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R1_H1_R1
