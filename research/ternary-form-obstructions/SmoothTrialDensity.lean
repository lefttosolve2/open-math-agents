import PrimeReciprocalWindow
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.Combinatorics.Enumerative.DoubleCounting

open Finset
namespace TernaryObstructions

private def primeWindow (a b : ℕ) := (Nat.primesLE b).filter (fun p => a<p)

private theorem in_window {a b p : ℕ} :
    p∈primeWindow a b ↔ a<p ∧ p≤b ∧ p.Prime := by
  simp only [primeWindow,mem_filter,Nat.mem_primesLE]; tauto

/-- A reciprocal upper bound controls the count of nonsmooth cofactors at every
shorter length. The smoothness parameter in Mathlib is a strict prime cutoff. -/
private theorem cofactor_count {M H R : ℕ} (rle : R≤H)
    (mass : ∑ p∈primeWindow M H, (1:ℝ)/p ≤ 9/10) :
    (R:ℝ)/10 ≤ ((Nat.smoothNumbersUpTo R (M+1)).card:ℝ) := by
  let S := (R+1).primesBelow \ (M+1).primesBelow
  have sub : S ⊆ primeWindow M H := by
    intro p h
    obtain ⟨lo,hi⟩ := mem_sdiff.mp h
    obtain ⟨le,pr⟩ := Nat.mem_primesBelow.mp lo
    have : M<p := by
      by_contra! nope
      exact hi (Nat.mem_primesBelow.mpr ⟨by omega,pr⟩)
    exact in_window.mpr ⟨this,by omega,pr⟩
  have floats : ∑ p∈S, ((R/p : ℕ):ℝ) ≤ (R:ℝ)*(9/10) := calc
    _ ≤ ∑ p∈S, (R:ℝ)*(1/p) := by
      apply sum_le_sum
      intro p hp
      have pos : (0:ℝ)<p := by exact_mod_cast (in_window.mp (sub hp)).2.2.pos
      rw [mul_one_div]
      exact (le_div_iff₀ pos).mpr (by exact_mod_cast Nat.div_mul_le_self R p)
    _ = (R:ℝ)*(∑ p∈S, (1:ℝ)/p) := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans mass) (by positivity)
  have rough : ((Nat.roughNumbersUpTo R (M+1)).card:ℝ) ≤ ∑ p∈S, ((R/p:ℕ):ℝ) := by
    exact_mod_cast Nat.roughNumbersUpTo_card_le R (M+1)
  have total : ((Nat.smoothNumbersUpTo R (M+1)).card:ℝ) +
      (Nat.roughNumbersUpTo R (M+1)).card = R := by exact_mod_cast Nat.smoothNumbersUpTo_card_add_roughNumbersUpTo_card R (M+1)
  linarith

private theorem few_factors {u n : ℕ} (pos : 0<u) (nz : 0<n) (small : n≤u^4)
    (Q : Finset ℕ) (prime : ∀ q∈Q, q.Prime ∧ u<q) :
    (Q.filter (fun q => q∣n)).card≤3 := by
  by_contra! big
  obtain ⟨S,sub,c⟩ := exists_subset_card_eq (show 4≤(Q.filter fun q=>q∣n).card from big)
  have dv := prod_primes_dvd n (s:=S) (fun q h => (prime q (mem_filter.mp (sub h)).1).1.prime)
    (fun q h => (mem_filter.mp (sub h)).2)
  have lt := prod_lt_prod_of_nonempty (f:=fun _ : ℕ => u) (g:=id)
    (fun _ (_ : _∈S) => pos) (fun q h => (prime q (mem_filter.mp (sub h)).1).2)
    (card_pos.mp (by omega : 0<S.card))
  simp only [prod_const,id_eq] at lt
  rw [c] at lt
  have le := Nat.le_of_dvd nz dv
  omega

private theorem count_cofactor_injections {q M L : ℕ} (hq : q.Prime) (fit : q≤M) :
    (Nat.smoothNumbersUpTo (L/q) (M+1)).card ≤
      ((Nat.smoothNumbersUpTo L (M+1)).filter fun n => q∣n).card := by
  apply card_le_card_of_injOn (fun r => q*r)
  · intro r hr
    obtain ⟨upper,smooth⟩ := Nat.mem_smoothNumbersUpTo.mp hr
    have fits : q*r ≤ L := by simpa only [Nat.mul_comm q] using (Nat.le_div_iff_mul_le hq.pos).mp upper
    refine mem_filter.mpr ⟨Nat.mem_smoothNumbersUpTo.mpr ⟨fits,Nat.mem_smoothNumbers'.mpr ?_⟩,
      dvd_mul_right q r⟩
    intro p pr div
    rcases pr.dvd_mul.mp div with h|h
    · have le := Nat.le_of_dvd hq.pos h
      omega
    · exact Nat.mem_smoothNumbers'.mp smooth p pr h
  · exact (fun _ _ _ _ eq => Nat.mul_left_cancel hq.pos eq)

/-- Positive reciprocal mass among the primes between √M and M guarantees
a positive fraction of M-smooth numbers through M², for M=2^(8t). -/
theorem smooth_square_lower (t : ℕ) (ht : 0<t) {c : ℝ}
    (mass : c ≤ ∑ q∈(Nat.primesLE (2^(8*t))).filter (fun q => 2^(4*t)<q), (1:ℝ)/q) :
    (c/60)*(2:ℝ)^(16*t) ≤ ((Nat.smoothNumbersUpTo (2^(16*t)) (2^(8*t)+1)).card:ℝ) := by
  classical
  let U : ℕ := 2^(4*t)
  let M : ℕ := 2^(8*t)
  let H : ℕ := 2^(12*t)
  let L : ℕ := 2^(16*t)
  let Q := primeWindow U M
  let S := Nat.smoothNumbersUpTo L (M+1)
  have up : 0<U := by dsimp [U]; positivity
  have ML : M≤L := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
  have prod : L=U*H := by dsimp [L,U,H]; rw [←pow_add]; congr 1; omega
  have fourth : L=U^4 := by dsimp [L,U]; rw [←pow_mul]; congr 1; omega
  have localMass : ∑ p∈primeWindow M H, (1:ℝ)/p ≤ 9/10 := by
    convert dyadic_prime_window_three_halves (2*t) (by omega) using 1
    simp only [primeWindow,M,H,←Nat.mul_assoc]
  have contributions (q : ℕ) (hq : q∈Q) :
      (L:ℝ)/20*(1/q) ≤ (S.filter fun n => q∣n).card := by
    obtain ⟨uq,qM,pr⟩ := in_window.mp hq
    have short : L/q≤H := by
      apply (Nat.div_le_iff_le_mul pr.pos).mpr
      have le := Nat.mul_le_mul_right H uq.le
      rw [prod,mul_comm H q]
      have hpos := pr.pos
      omega
    have sm := cofactor_count short localMass
    have inject : ((Nat.smoothNumbersUpTo (L/q) (M+1)).card:ℝ) ≤ (S.filter (fun n => q∣n)).card := by
      exact_mod_cast count_cofactor_injections (L:=L) pr qM
    have qpos : (0:ℝ)<q := by exact_mod_cast pr.pos
    have one : 1≤L/q := (Nat.le_div_iff_mul_le pr.pos).mpr (by simpa only [one_mul] using qM.trans ML)
    have all : L≤2*(L/q)*q := by
      have tot := Nat.mod_add_div L q
      have r := Nat.mod_lt L pr.pos
      have qle := Nat.mul_le_mul_right q one
      nlinarith only [tot,r,qle]
    have realAll : (L:ℝ)≤2*((L/q:ℕ):ℝ)*q := by exact_mod_cast all
    have half : (L:ℝ)/q ≤ 2*((L/q:ℕ):ℝ) := (div_le_iff₀ qpos).mpr realAll
    calc (L:ℝ)/20*(1/q) = ((L:ℝ)/q)/20 := by ring
         _ ≤ _ := by linarith only [half,sm,inject]
  have cap (n : ℕ) (hn : n∈S) : (Q.filter fun q=>q∣n).card≤3 := by
    obtain ⟨nL,sm⟩ := Nat.mem_smoothNumbersUpTo.mp hn
    exact few_factors up (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers sm)) (fourth ▸ nL)
      Q (fun q h => ⟨(in_window.mp h).2.2,(in_window.mp h).1⟩)
  have combined : ∑ q∈Q, (S.filter fun n => q∣n).card ≤ 3*S.card := calc
    _ = ∑ n∈S, (Q.filter fun q => q∣n).card := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (·∣·)
    _ ≤ ∑ _n∈S, 3 := sum_le_sum cap
    _ = _ := by simp [mul_comm]
  have combinedR : ∑ q∈Q, ((S.filter fun n => q∣n).card:ℝ) ≤ 3*S.card := by exact_mod_cast combined
  change c ≤ ∑ q∈Q,(1:ℝ)/q at mass
  have allReal : (L:ℝ)/20*c ≤ 3*S.card :=
    (mul_le_mul_of_nonneg_left mass (by positivity)).trans
      (by rw [mul_sum];exact (sum_le_sum contributions).trans combinedR)
  change (c/60)*(2:ℝ)^(16*t) ≤ (S.card:ℝ)
  have castL : (L:ℝ)=(2:ℝ)^(16*t) := by simp [L]
  rw [← castL]
  linarith

/-- Multiples of different primes larger than M are disjoint through M².
None occurs among the M-smooth integers. -/
theorem large_prime_floor_sum_add_smooth (M : ℕ) (P : Finset ℕ)
    (inert : ∀ p∈P, p.Prime ∧ M<p) :
    (∑ p∈P, M^2/p) + (Nat.smoothNumbersUpTo (M^2) (M+1)).card ≤ M^2 := by
  let multiples (p : ℕ) := (range (M^2+1)).filter (fun n => n≠0 ∧ p∣n)
  have apart : (P:Set ℕ).PairwiseDisjoint multiples := by
    intro p hp q hq ne
    refine disjoint_left.mpr ?_
    intro n pn qn
    obtain ⟨bound,nz,p_div⟩ := mem_filter.mp pn
    have q_div := (mem_filter.mp qn).2.2
    have cop := (Nat.coprime_primes (inert p hp).1 (inert q hq).1).2 ne
    have lower := Nat.le_of_dvd (Nat.pos_of_ne_zero nz) (cop.mul_dvd_of_dvd_of_dvd p_div q_div)
    have lt := Nat.mul_lt_mul_of_lt_of_lt (inert p hp).2 (inert q hq).2
    rw [mem_range,pow_two] at bound
    omega
  have sub : P.biUnion multiples ⊆ Nat.roughNumbersUpTo (M^2) (M+1) := by
    intro n hn
    obtain ⟨p,hp,h⟩ := mem_biUnion.mp hn
    obtain ⟨bound,nz,pd⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨bound,nz,fun smooth => ?_⟩
    have lt := Nat.mem_smoothNumbers'.mp smooth p (inert p hp).1 pd
    have big := (inert p hp).2
    omega
  have bound := card_le_card sub
  rw [card_biUnion apart] at bound
  have eq : (∑ p∈P, (multiples p).card)=∑ p∈P, M^2/p :=
    sum_congr rfl (fun p _ => Nat.card_multiples' (M^2) p)
  rw [eq] at bound
  have count := Nat.smoothNumbersUpTo_card_add_roughNumbersUpTo_card (M^2) (M+1)
  omega

/-- A uniform gap for the cumulative floor sum over large selected primes. -/
theorem smooth_floor_gap (t : ℕ) (ht : 0<t) {c : ℝ}
    (mass : c ≤ ∑ q∈(Nat.primesLE (2^(8*t))).filter (fun q => 2^(4*t)<q), (1:ℝ)/q)
    (P : Finset ℕ) (good : ∀ p∈P, p.Prime ∧ 2^(8*t)<p) :
    ((∑ p∈P, 2^(16*t)/p : ℕ):ℝ) ≤ (1-c/60)*(2:ℝ)^(16*t) := by
  have cap := large_prime_floor_sum_add_smooth (2^(8*t)) P good
  have eq : ((2:ℕ)^(8*t))^2=2^(16*t) := by rw [←pow_mul];congr 1;omega
  rw [eq] at cap
  have capR : ((∑ p∈P, 2^(16*t)/p : ℕ):ℝ) +
      ((Nat.smoothNumbersUpTo (2^(16*t)) (2^(8*t)+1)).card:ℝ) ≤ (2:ℝ)^(16*t) := by
    exact_mod_cast cap
  have low := smooth_square_lower t ht mass
  linarith

end TernaryObstructions
