import OMAReductions.R_oeis_a246780_R2

/-! The first 31 terms are certified by raising both floor inequalities to the index.
Exact integer arithmetic, followed by the least-index definition, gives the first sixteen records. -/
-- Credit: @ordinarybob
namespace OMAProof.PrimeRootRecords
open OMA.S_oeis_a246780

private def primeTable (n : ℕ) := ([0,2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127] : List ℕ).getD n 0
private def valTable (n : ℕ) := ([0,2,2,3,4,6,6,8,8,9,11,11,12,13,13,13,14,15,15,16,16,16,17,17,18,19,19,19,19,19,19,21] : List ℕ).getD n 0
private def posTable (i : ℕ) := ([1,3,4,5,7,9,10,12,13,16,17,19,22,24,25,31] : List ℕ).getD i 0

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
private lemma integer_cert : ∀ i : Fin 32, 0  <  i.val →
    (primeTable i).Prime ∧ Nat.count Nat.Prime (primeTable i)=i.val-1 ∧
    (primeTable i+valTable i)^i.val  ≤  (primeTable i)^(i.val+1) ∧
    (primeTable i)^(i.val+1)  <  (primeTable i+valTable i+1)^i.val := by decide

private lemma root_floor {n p d : ℕ} (hn : 0  <  n) (hp : 0  <  p)
    (lo : (p+d)^n ≤ p^(n+1)) (hi : p^(n+1) < (p+d+1)^n) :
    ⌊(p:ℝ)^(1+1/(n:ℝ))⌋₊=p+d := by
  let x:=(p:ℝ)^(1+1/(n:ℝ))
  have hx : 0  ≤  x := Real.rpow_nonneg (Nat.cast_nonneg p) _
  have nz : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have pow : x^n=(p:ℝ)^(n+1) := by
    change ((p:ℝ)^(1+1/(n:ℝ)))^n=_
    rw [←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg p)]
    have expo : (1+1/(n:ℝ))*(n:ℝ)=((n+1:ℕ):ℝ) := by push_cast;field_simp
    rw [expo,Real.rpow_natCast]
  change ⌊x⌋₊=p+d
  rw [Nat.floor_eq_iff hx]
  constructor
  · apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) hx hn.ne').mp
    rw [pow];exact_mod_cast lo
  · apply (pow_lt_pow_iff_left₀ hx (by positivity) hn.ne').mp
    rw [pow];exact_mod_cast hi

private lemma b_table {n : ℕ} (hn : 0 < n) (hl : n ≤ 31) : b n=valTable n := by
  obtain ⟨hp,hc,lo,hi⟩:=integer_cert ⟨n,by omega⟩ hn
  change (primeTable n).Prime at hp
  change Nat.count Nat.Prime (primeTable n)=n-1 at hc
  have pn : Nat.nth Nat.Prime (n-1)=primeTable n := by rw [←hc];exact Nat.nth_count hp
  unfold b;rw [pn,root_floor (n:=n) (p:=primeTable n) (d:=valTable n) hn hp.pos lo hi];omega

private abbrev Step (i j : ℕ) := 0 < i ∧ i < j ∧ j ≤ 31 ∧ valTable i < valTable j ∧
  (∀ l : Fin 32, 0 < l.val → l.val < i → valTable l≠valTable i) ∧
  (∀ l : Fin 32, i < l.val → l.val < j → valTable l ≤ valTable i)

set_option maxRecDepth 8000 in
private lemma step_cert : ∀ i : Fin 15, Step (posTable i) (posTable (i.val+1)) := by decide

private lemma least {S : Set ℕ} {z : ℕ} (mem : z∈S) (bound : ∀ x∈S,z ≤ x) : sInf S=z :=
  le_antisymm (Nat.sInf_le mem) (bound _ (Nat.sInf_mem ⟨z,mem⟩))

private lemma next_step {i j : ℕ} (h : Step i j) : nextVal (valTable i)=valTable j := by
  obtain ⟨ip,ij,jl,rise,before,between⟩:=h
  have first : firstPos (valTable i)=i := by
    unfold firstPos;apply least
    · exact ⟨ip,b_table ip (by omega)⟩
    · rintro m ⟨mp,mv⟩
      by_contra! earlier
      have hne:=before ⟨m,by omega⟩ mp earlier
      exact hne ((b_table mp (by omega)).symm.trans mv)
  unfold nextVal
  have next : sInf {m : ℕ | firstPos (valTable i) <  m ∧ valTable i < b m}=j := by
    rw [first];apply least
    · exact ⟨ij,(b_table (by omega) jl).symm ▸ rise⟩
    · rintro m ⟨im,mv⟩
      by_contra! mj
      have hle := between ⟨m,by omega⟩ im mj
      have bm:=b_table (by omega : 0  <  m) (by omega : m ≤ 31)
      change valTable m  ≤  valTable i at hle
      omega
  rw [next];exact b_table (by omega) jl

private lemma seq_table (i : ℕ) : i ≤ 15 → seq i=valTable (posTable i) := by
  induction i with
  | zero => intro _; exact b_table (n:=1) (by decide) (by decide)
  | succ i ih =>
    intro sm
    rw [seq,ih (by omega)]
    exact next_step (step_cert ⟨i,by omega⟩)

theorem records : a 16=21 ∧ b 31=21 ∧ ∀ n : ℕ, 1 ≤ n → n < 31 → b n ≤ 20 := by
  refine ⟨seq_table 15 (by decide),b_table (n:=31) (by decide) (by decide),?_⟩
  intro n hn he;rw [b_table hn (by omega)]
  have hh : ∀ i : Fin 31, valTable i  ≤  20 := by decide
  exact hh ⟨n,he⟩
end OMAProof.PrimeRootRecords

theorem OMA.solution : OMA.R_oeis_a246780_R2.H2 := OMAProof.PrimeRootRecords.records

