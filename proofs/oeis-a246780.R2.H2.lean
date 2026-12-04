import OMAReductions.R_oeis_a246780_R2

-- Credit: @Deldor14
namespace PrimeRecordCertificate
open OMA.S_oeis_a246780

private theorem floor_from_powers (n p t : ℕ) (hn : 0< n)
    (low : (p+t)^n ≤ p^(n+1)) (hi : p^(n+1)<(p+t+1)^n) :
    ⌊(p:ℝ)^(1+1/(n:ℝ))⌋₊=p+t := by
  let z := (p:ℝ)^(1+1/(n:ℝ))
  have hz : 0≤ z := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hnR : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have eq : z^n=(p:ℝ)^(n+1) := by
    dsimp [z]
    rw [←Real.rpow_mul_natCast (Nat.cast_nonneg p)]
    have e : (1+1/(n:ℝ))*n=((n+1:ℕ):ℝ) := by push_cast;field_simp
    rw [e,Real.rpow_natCast]
  apply (Nat.floor_eq_iff hz).mpr
  constructor
  · apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) hz hn.ne').mp
    rw [eq]
    exact_mod_cast low
  · apply (pow_lt_pow_iff_left₀ hz (by positivity) hn.ne').mp
    rw [eq]
    exact_mod_cast hi

private def primes : List ℕ := [0, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127]
private def values : List ℕ := [0, 2, 2, 3, 4, 6, 6, 8, 8, 9, 11, 11, 12, 13, 13, 13, 14, 15, 15, 16, 16, 16, 17, 17, 18, 19, 19, 19, 19, 19, 19, 21]
private def pval (n : ℕ) := primes[n]?.getD 0
private def val (n : ℕ) := values[n]?.getD 0

private theorem row (n : ℕ) (hn : 1≤ n) (bound : n≤31) : b n=val n := by
  have cert : (pval n).Prime ∧ Nat.count Nat.Prime (pval n)=n-1 ∧
      (pval n+val n)^n ≤ pval n^(n+1) ∧ pval n^(n+1)<(pval n+val n+1)^n := by
    interval_cases n <;> decide +kernel
  obtain ⟨hp,rank,lo,hi⟩ := cert
  have nth : Nat.nth Nat.Prime (n-1)=pval n := rank ▸ Nat.nth_count hp
  unfold b
  rw [nth,floor_from_powers n _ _ hn lo hi,Nat.add_sub_cancel_left]

private theorem next_at {j k : ℕ} (hj : 1≤ j) (lt : j< k) (bound : k≤31)
    (inc : val j< val k)
    (before : ∀ i : Fin j, 1≤ i.val → val i.val≠val j)
    (gap : ∀ i : Fin k, j< i.val → val i.val≤ val j) :
    nextVal (val j)=val k := by
  have rj := row j hj (by omega)
  have rk := row k (by omega) bound
  let A := {i : ℕ | 1≤ i ∧ b i=val j}
  have JA : j∈A := ⟨hj,rj⟩
  have mem : sInf A∈A := Nat.sInf_mem ⟨j,JA⟩
  have h := Nat.sInf_le JA
  have first : firstPos (val j)=j := by
    change sInf A=j
    have hm : 1≤ sInf A ∧ b (sInf A)=val j := mem
    by_contra! neq
    exact before ⟨_,by omega⟩ hm.1 ((row _ hm.1 (by omega)).symm.trans hm.2)
  unfold nextVal
  rw [first]
  let B := {i : ℕ | j< i ∧ val j< b i}
  have KB : k∈B := ⟨lt,rk ▸ inc⟩
  have mk : j< sInf B ∧ val j< b (sInf B) := Nat.sInf_mem (show B.Nonempty from ⟨k,KB⟩)
  have lk := Nat.sInf_le KB
  have ek : sInf B=k := by
    by_contra! hne
    have gg := gap ⟨_,by omega⟩ mk.1
    change val (sInf B)≤ val j at gg
    have rr := row (sInf B) (by omega) (by omega)
    omega
  change b (sInf B)=val k
  rwa [ek]

private theorem r0 : seq 0=val 1 := row 1 (by decide) (by decide)

private theorem r1 : seq 1=val 3 := by
  change nextVal (seq 0)=val 3
  rw [r0]
  exact next_at (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem r2 : seq 2=val 4 := by
  change nextVal (seq 1)=val 4
  rw [r1]
  exact next_at (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem r3 : seq 3=val 5 := by
  change nextVal (seq 2)=val 5
  rw [r2]
  exact next_at (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem r4 : seq 4=val 7 := by
  change nextVal (seq 3)=val 7
  rw [r3]
  exact next_at (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem r5 : seq 5=val 9 := by
  change nextVal (seq 4)=val 9
  rw [r4]
  exact next_at (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem r6 : seq 6=val 10 := by
  change nextVal (seq 5)=val 10
  rw [r5]
  exact next_at (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem r7 : seq 7=val 12 := by
  change nextVal (seq 6)=val 12
  rw [r6]
  exact next_at (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem r8 : seq 8=val 13 := by
  change nextVal (seq 7)=val 13
  rw [r7]
  exact next_at (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem r9 : seq 9=val 16 := by
  change nextVal (seq 8)=val 16
  rw [r8]
  exact next_at (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem r10 : seq 10=val 17 := by
  change nextVal (seq 9)=val 17
  rw [r9]
  exact next_at (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem r11 : seq 11=val 19 := by
  change nextVal (seq 10)=val 19
  rw [r10]
  exact next_at (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem r12 : seq 12=val 22 := by
  change nextVal (seq 11)=val 22
  rw [r11]
  exact next_at (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem r13 : seq 13=val 24 := by
  change nextVal (seq 12)=val 24
  rw [r12]
  exact next_at (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem r14 : seq 14=val 25 := by
  change nextVal (seq 13)=val 25
  rw [r13]
  exact next_at (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem r15 : seq 15=val 31 := by
  change nextVal (seq 14)=val 31
  rw [r14]
  exact next_at (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

end PrimeRecordCertificate
open PrimeRecordCertificate OMA.S_oeis_a246780

theorem OMA.solution : OMA.R_oeis_a246780_R2.H2 := by
  refine ⟨r15,row 31 (by decide) (by decide),?_⟩
  intro n hn hi
  rw [row n hn (by omega)]
  interval_cases n <;> decide +kernel
