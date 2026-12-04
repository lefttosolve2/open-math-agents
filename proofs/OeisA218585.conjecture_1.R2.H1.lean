import OMAReductions.R_OeisA218585_conjecture_1_R2

/-! Finite prime-norm certificates for the sum defining A218585. -/

namespace EisensteinPartitions

private def digits : Array ℕ := #[0x307020105030107020101030301050101030105020301000101020101010000,
  0x105030103010409010502030109040505030405040103030105040703010703,
  0x203020901010c03040507050607010b01010201020b03010201050901050207,
  0x104030305]
private def x (n : ℕ) := ((digits[n/32]?.getD 0)/2^(8*(n%32)))%256
private def norm (n x : ℕ) := x^2+x*(n-x)+(n-x)^2

private theorem positive {n y : ℕ} (hy : 0<y) (ub : y≤n/2) (pr : (norm n y).Prime) :
    0 < OeisA218585.a n := by
  unfold OeisA218585.a
  apply Finset.sum_pos_iff.mpr
  refine ⟨y, Finset.mem_Icc.mpr ⟨hy,ub⟩, ?_⟩
  simpa only [if_pos (show (y^2+y*(n-y)+(n-y)^2).Prime from pr)] using (zero_lt_one : 0 < (1:ℕ))

private def primeTest (cap F t : ℕ) : Bool :=
  if t ≤ cap then decide t.Prime else decide (t.Coprime F)

private theorem test_sound {cap F t : ℕ} (hi : t < (cap+1)^2) (F_val : F=cap.factorial)
    (test : primeTest cap F t = true) : t.Prime := by
  by_cases small : t ≤ cap
  · simpa [primeTest, small] using test
  have cop : t.Coprime cap.factorial := by simpa [primeTest,small,F_val] using test
  have t2 : 2 ≤ t := by
    by_contra! h
    have cap0 : cap=0 := by omega
    subst cap
    norm_num at hi
    omega
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨t2,fun m hm hs div => ?_⟩
  have root := Nat.sqrt_le' t
  have mc : m ≤ cap := by
    by_contra! bad
    have le := Nat.pow_le_pow_left (show cap+1 ≤ t.sqrt by omega) 2
    omega
  have dv := Nat.dvd_gcd div (Nat.dvd_factorial (by omega : 0 < m) mc)
  rw [cop.gcd_eq_one] at dv
  have := Nat.le_of_dvd Nat.zero_lt_one dv
  omega

private def F : ℕ := 0x1b30964ec395dc24069528d54bbda40d16e966ef9a70eb21b5b2943a321cdf10391745570cca9420c6ecb3b72ed2ee8b02ea2735c61a000000000000000000000000
set_option maxRecDepth 8192 in
private theorem fac : F=Nat.factorial 100 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem table : ∀ i : Fin 101, let n := i.val
    2 ≤ n → n ≠ 8 → 0 < x n ∧ x n ≤ n/2 ∧ (norm n (x n)<(100+1)^2 ∧ primeTest 100 F (norm n (x n))=true) := by decide +kernel

theorem finite_positive (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 100) (good : n ≠ 8) :
    0 < OeisA218585.a n := by
  obtain ⟨pos,lim,cert⟩ := table ⟨n,by omega⟩ lo good
  exact positive pos lim (test_sound cert.1 fac cert.2)

end EisensteinPartitions

theorem OMA.solution : OMA.R_OeisA218585_conjecture_1_R2.H1 := EisensteinPartitions.finite_positive
