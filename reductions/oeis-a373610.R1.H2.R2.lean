import OMAReductions.R_oeis_a373610_R1

/-!
Square discriminants cannot be exceptional, including the small cases. A practical factor in a
multiplicative interval yields a representation for each choice of sign of the octagonal index.
The remaining targets split according to the prime divisors of the squarefree part of 3n+1.

Credit: @Deldor14
The divisor-sum and multiplication lemmas in PracticalOctagonal below are reused from the
merged sibling reduction oeis-a373610.R1.H2.R1, which credits @timzbinden08-afk and
Margenstern's product lemma (Somu and Tran, Journal of Integer Sequences 27 (2024), Lemma 4).
-/

namespace PracticalOctagonal
open OMA.S_oeis_a373610

/-- Every number up to the total of a complete finset is a sum of some of its elements. -/
lemma complete_subsetSum (S : Finset ℕ) (hS : (∀ x ∈ S, x ≤ 1 + ∑ y ∈ S.filter (· < x), y)) :
    ∀ N ≤ ∑ y ∈ S, y, ∃ T ⊆ S, ∑ y ∈ T, y = N := by
  induction S using Finset.induction_on_max with
  | empty =>
    intro N hN
    exact ⟨∅, Finset.empty_subset _, by simp at hN ⊢; omega⟩
  | insert M S hlt ih =>
    have hMS : M ∉ S := fun h => lt_irrefl _ (hlt M h)
    have hS' : (∀ x ∈ S, x ≤ 1 + ∑ y ∈ S.filter (· < x), y) := by
      intro x hx
      have h1 := hS x (Finset.mem_insert_of_mem hx)
      have hxM := hlt x hx
      rwa [Finset.filter_insert, if_neg (by omega)] at h1
    have hM := hS M (Finset.mem_insert_self M S)
    rw [Finset.filter_insert, if_neg (lt_irrefl M), Finset.filter_true_of_mem hlt] at hM
    intro N hN
    rw [Finset.sum_insert hMS] at hN
    by_cases h : N ≤ ∑ y ∈ S, y
    · obtain ⟨T, hT, hsum⟩ := ih hS' N h
      exact ⟨T, hT.trans (Finset.subset_insert M S), hsum⟩
    · obtain ⟨T, hT, hsum⟩ := ih hS' (N - M) (by omega)
      refine ⟨insert M T, Finset.insert_subset_insert M hT, ?_⟩
      have hMT : M ∉ T := fun h => hMS (hT h)
      rw [Finset.sum_insert hMT, hsum]
      omega

/-- The divisors of a practical number form a complete finset. -/
lemma complete_divisors {m : ℕ} (hm : IsPractical m) : (∀ x ∈ m.divisors, x ≤ 1 + ∑ y ∈ m.divisors.filter (· < x), y) := by
  intro x hx
  have hxm : x ≤ m := Nat.divisor_le hx
  have hx0 : 0 < x := Nat.pos_of_mem_divisors hx
  obtain ⟨T, hT, hsum⟩ := hm.2 (x - 1) (by omega)
  have hsub : T ⊆ m.divisors.filter (· < x) := by
    intro d hd
    rw [Finset.mem_filter]
    refine ⟨hT hd, ?_⟩
    have hdle : d ≤ ∑ i ∈ T, i := Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) hd
    omega
  have h2 : ∑ i ∈ T, i ≤ ∑ y ∈ m.divisors.filter (· < x), y :=
    Finset.sum_le_sum_of_subset (f := fun i : ℕ => i) hsub
  omega

/-- A practical number represents every number up to the sum of its divisors. -/
lemma practical_subsetSum_sigma {m : ℕ} (hm : IsPractical m) {N : ℕ}
    (hN : N ≤ ∑ d ∈ m.divisors, d) : ∃ T ⊆ m.divisors, ∑ d ∈ T, d = N :=
  complete_subsetSum _ (complete_divisors hm) N hN

/-- Margenstern's lemma: if `m` is practical and `0 < n ≤ σ(m) + 1` then `m * n` is practical. -/
lemma practical_mul {m n : ℕ} (hm : IsPractical m) (hn0 : 0 < n)
    (hn : n ≤ ∑ d ∈ m.divisors, d + 1) : IsPractical (m * n) := by
  have hmn : 0 < m * n := Nat.mul_pos hm.1 hn0
  refine ⟨hmn, ?_⟩
  intro N hN
  have hr : N % n < n := Nat.mod_lt _ hn0
  have hq : N / n < m := (Nat.div_lt_iff_lt_mul hn0).mpr hN
  obtain ⟨R, hR, hRs⟩ := practical_subsetSum_sigma hm (N := N % n) (by omega)
  obtain ⟨Q, hQ, hQs⟩ := hm.2 (N / n) hq
  refine ⟨R ∪ Q.image (n * ·), ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Nat.mem_divisors.mpr
        ⟨Dvd.dvd.mul_right (Nat.dvd_of_mem_divisors (hR hx)) n, hmn.ne'⟩
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
      refine Nat.mem_divisors.mpr ⟨?_, hmn.ne'⟩
      rw [Nat.mul_comm m n]
      exact Nat.mul_dvd_mul_left n (Nat.dvd_of_mem_divisors (hQ hd))
  · have hdisj : Disjoint R (Q.image (n * ·)) := by
      rw [Finset.disjoint_left]
      intro x hxR hxQ
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hxQ
      have hd0 : 0 < d := Nat.pos_of_mem_divisors (hQ hd)
      have h1 : n * d ≤ N % n := by
        rw [← hRs]; exact Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) hxR
      have h2 : n ≤ n * d := Nat.le_mul_of_pos_right n hd0
      omega
    rw [Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hn0 h),
      ← Finset.mul_sum, hRs, hQs]
    have := Nat.div_add_mod N n
    omega

lemma practical_one : IsPractical 1 := by
  refine ⟨by decide,?_⟩
  intro m hm
  have eq : m=0 := by omega
  exact ⟨∅,Finset.empty_subset _,by simp [eq]⟩

lemma one_le_sigma {m : ℕ} (hm : 0 < m) : 1 ≤ ∑ d ∈ m.divisors, d :=
  Finset.single_le_sum (f := fun d => d) (fun i _ => Nat.zero_le i)
    (Nat.one_mem_divisors.mpr hm.ne')

lemma practical_two_pow (a : ℕ) : IsPractical (2 ^ a) := by
  induction a with
  | zero => simpa using practical_one
  | succ a ih =>
    rw [pow_succ]
    exact practical_mul ih (by norm_num) (by have := one_le_sigma ih.1; omega)

end PracticalOctagonal

open OMA.S_oeis_a373610 PracticalOctagonal
namespace OctagonalSquare

private theorem mul_small {d c : ℕ} (hd : IsPractical d) (hc : 0 < c) (hle : c ≤ d) :
    IsPractical (d*c) := by
  apply practical_mul hd hc
  have hh : d ≤ ∑ t ∈ d.divisors, t := Finset.single_le_sum (f:=fun i : ℕ => i)
    (fun i _ => Nat.zero_le i) (Nat.mem_divisors_self _ hd.1.ne')
  omega

private theorem first_band (x : ℕ) (hlo : 16 ≤ x) (hhi : x < 64) :
    ∃ d : ℕ, IsPractical d ∧ d % 3 = 1 ∧ d ≤ x ∧ x < 2*d ∧ 4 ≤ d := by
  by_cases h : x < 32
  · exact ⟨16, practical_two_pow 4, rfl, by omega, by omega, by decide⟩
  by_cases h' : x < 56
  · exact ⟨28, practical_mul (m:=4) (n:=7) (practical_two_pow 2) (by decide)
      (by decide), rfl, by omega, by omega, by decide⟩
  · exact ⟨40, mul_small (d:=8) (c:=5) (practical_two_pow 3) (by decide) (by decide),
      rfl, by omega, by omega, by decide⟩

/-- A practical integer congruent to 1 modulo 3 occurs in every interval (x/2, x], x ≥ 16. -/
theorem practical_window (x : ℕ) (hx : 16 ≤ x) :
    ∃ d : ℕ, IsPractical d ∧ d % 3 = 1 ∧ d ≤ x ∧ x < 2*d ∧ 4 ≤ d := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h : x < 64
    · exact first_band x hx h
    obtain ⟨d,hp,hm,hl,hu,hd⟩ := ih (x/4) (by omega) (by omega)
    exact ⟨d*4,mul_small hp (by decide) hd,by omega,by omega,by omega,by omega⟩

private theorem from_factors {n s d c k : ℕ} (hn : 3*n+1=s^2)
    (hp : IsPractical d) (hc : 0 < c) (hcd : c ≤ d) (hk : 0 < k)
    (hf : ((s:ℤ)+(3*(k:ℤ)-1)=d ∧ (s:ℤ)-(3*(k:ℤ)-1)=3*c) ∨
           ((s:ℤ)-(3*(k:ℤ)-1)=d ∧ (s:ℤ)+(3*(k:ℤ)-1)=3*c)) : n ∉ S := by
  intro hnS
  apply hnS.2
  refine ⟨d*c,k,mul_small hp hc hcd,?_⟩
  have hid : (s:ℤ)^2 - (3*(k:ℤ)-1)^2 = 3*d*c := by
    rw [sq_sub_sq]
    rcases hf with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rw [h1,h2] <;> ring
  zify [show 2 ≤ 3*k by omega] at hn ⊢
  nlinarith

/-- Every sufficiently large integer with square octagonal discriminant has a representation. -/
theorem discriminant_square {n s : ℕ} (hs : 32 ≤ s) (hn : 3*n+1 = s^2) : n ∉ S := by
  have hres : s%3 = 1 ∨ s%3 = 2 := by
    by_contra! h
    have hz : s%3=0 := by omega
    obtain ⟨a,ha⟩ := Nat.dvd_of_mod_eq_zero hz
    rw [ha] at hn
    have he : (3*a)^2 = 3*(3*a^2) := by ring
    omega
  rcases hres with h | h
  · obtain ⟨a,hp,hm,hl,hu,ha⟩ := practical_window (s/2) (by omega)
    let d := a*2
    have hp' : IsPractical d := mul_small hp (by decide) (by omega)
    have hd₁ : d ≤ s := by dsimp [d]; omega
    have hd₂ : s < 2*d := by dsimp [d]; omega
    have hmod : d%3=2 := by dsimp [d]; omega
    let k := (s+1-d)/3
    let c := (2*s-d)/3
    apply from_factors hn hp' (c:=c) (k:=k)
    · dsimp [c]; omega
    · dsimp [c]; omega
    · dsimp [k]; omega
    · right; dsimp [k,c]; constructor <;> omega
  · obtain ⟨d,hp,hm,hl,hu,_⟩ := practical_window (2*s-1) (by omega)
    let k := (d+1-s)/3
    let c := (2*s-d)/3
    apply from_factors hn hp (c:=c) (k:=k)
    · dsimp [c]; omega
    · dsimp [c]; omega
    · dsimp [k]; omega
    · left; dsimp [k,c]; constructor <;> omega

private def checkFactors (a : ℕ) : List ℕ → Bool
  | [] => true
  | f :: fs => decide (0 < f ∧ f ≤ (∑ d ∈ a.divisors, d) + 1) && checkFactors (a*f) fs

private theorem checkFactors_sound (fs : List ℕ) (a : ℕ) (ha : IsPractical a)
    (h : checkFactors a fs = true) : IsPractical (a*fs.prod) := by
  induction fs generalizing a with
  | nil => simpa using ha
  | cons f fs ih =>
    simp only [checkFactors, Bool.and_eq_true, decide_eq_true_eq] at h
    simpa [Nat.mul_assoc] using ih (a*f) (practical_mul ha h.1.1 h.1.2) h.2

private def smallCheck (s : ℕ) : Bool :=
  let n := (s^2-1)/3
  [0,1].any fun k =>
    let o := k*(3*k-2)
    let p := n-o
    decide (0 < p ∧ n = p+o) && checkFactors 1 p.primeFactorsList

/-- No positive exception, including among the small values, has a square discriminant. -/
theorem square_discriminant_not_exception {n : ℕ} (h : IsSquare (3*n+1)) : n ∉ S := by
  obtain ⟨s,hs⟩ := h
  have hn : 3*n+1=s^2 := by simpa [pow_two] using hs
  by_cases hlarge : 32 ≤ s
  · exact discriminant_square hlarge hn
  by_cases h0 : n = 0
  · rintro ⟨hnpos,_⟩; omega
  have hs' : 1 < s := by by_contra! hle; interval_cases s <;> simp_all
  have hn' : (s^2-1)/3 = n := by omega
  have hcert : ∀ t : Fin 32, 1 < t.val → t.val^2%3=1 → smallCheck t.val = true := by decide +kernel
  have hc := hcert ⟨s,by omega⟩ hs' (by dsimp; omega)
  unfold smallCheck at hc
  dsimp only at hc
  obtain ⟨k,_,hk⟩ := List.any_eq_true.mp hc
  rw [hn'] at hk
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hk
  let p := n-k*(3*k-2)
  have hp : IsPractical p := by
    have hh := checkFactors_sound p.primeFactorsList 1 practical_one hk.2
    have hn0 : p ≠ 0 := (show 0 < p from hk.1.1).ne'
    simpa only [one_mul,Nat.prod_primeFactorsList hn0] using hh
  exact fun hS => hS.2 ⟨p,k,hp,hk.1.2⟩

end OctagonalSquare

namespace OMA.R_oeis_a373610_R1_H2_R2

open OMA.S_oeis_a373610

/-- The squarefree part of the discriminant has a prime divisor equal to 1 modulo 3. -/
def H1 : Prop := ∀ n a b p : ℕ, 4005819 < n → 3*n+1=a^2*b → Squarefree b →
    p.Prime → p ∣ b → p%3=1 → n ∉ S

/-- All prime divisors of the squarefree part are 2 modulo 3, including at least two distinct ones. -/
def H2 : Prop := ∀ n a b p q : ℕ, 4005819 < n → 3*n+1=a^2*b → Squarefree b →
    (∀ t : ℕ, t.Prime → t ∣ b → t%3=2) →
    p.Prime → q.Prime → p ∣ b → q ∣ b → p ≠ q → n ∉ S

theorem main : H1 → H2 → OMA.R_oeis_a373610_R1.H2 := by
  intro one two n hn
  by_contra! hlarge
  obtain ⟨b,a,hb,_,hfac,hfree⟩ := Nat.sq_mul_squarefree_of_pos (show 0<3*n+1 by omega)
  have hns : b ≠ 1 := by
    rintro rfl
    apply OctagonalSquare.square_discriminant_not_exception _ hn
    exact ⟨a,by simpa [pow_two] using hfac.symm⟩
  by_cases h : ∃ p : ℕ, p.Prime ∧ p ∣ b ∧ p%3=1
  · obtain ⟨p,hp,hd,hm⟩ := h
    exact one n a b p hlarge hfac.symm hfree hp hd hm hn
  have hb₃ : b%3=1 := by
    have small : ∀ i j : Fin 3, (i.val^2*j.val)%3 = 1 → j.val=1 := by decide
    apply small ⟨a%3,Nat.mod_lt _ (by decide)⟩ ⟨b%3,Nat.mod_lt _ (by decide)⟩
    change ((a%3)^2*(b%3))%3=1
    calc ((a%3)^2*(b%3))%3 = (a^2*b)%3 :=
           ((Nat.mod_modEq a 3).pow 2).mul (Nat.mod_modEq b 3)
         _ = 1 := by rw [hfac]; omega
  have hall (p : ℕ) (hp : p.Prime) (hd : p ∣ b) : p%3=2 := by
    have hu : p%3≠1 := fun hh => h ⟨p,hp,hd,hh⟩
    have hz : p%3≠0 := by
      intro hh
      have hh' := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hh) hd
      have hm := Nat.mod_eq_zero_of_dvd hh'
      omega
    omega
  obtain ⟨p,hp,⟨c,he⟩⟩ := Nat.exists_prime_and_dvd hns
  have hpb : p ∣ b := ⟨c,he⟩
  have hc : c ≠ 1 := by
    rintro rfl
    have hp₂ := hall p hp hpb
    simp only [mul_one] at he
    omega
  obtain ⟨q,hq,hqc⟩ := Nat.exists_prime_and_dvd hc
  have hqb : q ∣ b := he ▸ dvd_mul_of_dvd_right hqc p
  have hne : p ≠ q := by
    rintro rfl
    exact Nat.squarefree_iff_prime_squarefree.mp hfree p hp
      (he ▸ Nat.mul_dvd_mul_left p hqc)
  exact two n a b p q hlarge hfac.symm hfree hall hp hq hpb hqb hne hn

end OMA.R_oeis_a373610_R1_H2_R2
