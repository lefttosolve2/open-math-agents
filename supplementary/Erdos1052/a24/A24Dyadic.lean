import A24Cap
import A24PrivateWitness
import A24PrivateChecks

/-! Each high coordinate of the actual profile requires a different large prime of the number. -/
namespace Erdos1052.Fifth73
open PrivateFactor
set_option maxRecDepth 8192

private theorem dyadic_split (e : ℕ) (pos : 0 < e) :
    ∃ j m : ℕ, Odd m ∧ e=2^j*m := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    by_cases odd : Odd e
    · exact ⟨0,e,odd,by simp⟩
    have even := Nat.not_odd_iff_even.mp odd
    obtain ⟨t,ht⟩ := even
    obtain ⟨j,m,hm,eq⟩ := ih t (by omega) (by omega)
    exact ⟨j+1,m,hm,by rw [ht,eq,pow_succ]; ring⟩

private theorem belongs_after {n b} (c : Case n) (hb : b=41 ∨ b=61)
    (exactB : n.factorization b=2) (i : Fin 5) : seed i ∈ afterSquares n b := by
  obtain ⟨a1,a2,a3,a4,a5⟩ := compulsory_bases c.perfect c.binary c.fifth (compulsory_squares c).1
  have facts := (by decide : ∀ i, (seed i).Prime ∧ seed i ∉ anchors ∧ seed i ≠ 29 ∧
    seed i ≠ 41 ∧ seed i ≠ 61) i
  have hd : seed i ∣ n := by fin_cases i <;> assumption
  exact Finset.mem_erase.mpr ⟨by rcases hb with rfl|rfl <;> tauto,
    Finset.mem_erase.mpr ⟨facts.2.2.1,Finset.mem_sdiff.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨facts.1,hd,c.perfect.2.ne'⟩,facts.2.1⟩⟩⟩

theorem actual_high_witness {n : ℕ} (c : Case n) (i : Fin 5)
    (high : exponentClass (n.factorization (seed i)) = 4) :
    ∃ q : ℕ, q ∈ n.primeFactors ∧ 1000000 < q ∧ q ∉ labels ∧
      q ∣ seed i ^ 131072 - 1 ∧ ∀ t : Fin 5, t ≠ i → ¬q ∣ seed t^131072-1 := by
  obtain ⟨e29,choice⟩ := compulsory_squares c
  obtain ⟨b,hb,eb⟩ : ∃ b : ℕ, (b=41 ∨ b=61) ∧ n.factorization b=2 := by
    rcases choice with h|h
    · exact ⟨41,Or.inl rfl,h⟩
    · exact ⟨61,Or.inr rfl,h⟩
  have mem := belongs_after c hb eb i
  have rem := (Finset.mem_erase.mp (Finset.mem_erase.mp mem).2).2
  have pos := factor_positive (Finset.mem_sdiff.mp rem).1
  have bound := case_exponent_cap c hb eb mem ((by decide : ∀ i, 37 ≤ seed i) i)
  obtain ⟨j,m,odd,fact⟩ := dyadic_split _ pos
  have div := high_exponent _ (remaining_spec c rem).2.1 high
  have low : 5 ≤ j := by
    by_contra! lt
    have step : 2^j*2 ∣ n.factorization (seed i) :=
      (by rw [←pow_succ]; exact pow_dvd_pow 2 (by omega) : 2^j*2 ∣ 2^5).trans div
    rw [fact,Nat.mul_dvd_mul_iff_left (pow_pos (by decide) _)] at step
    exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr step)
  have upper : j ≤ 16 := by
    by_contra! gt
    have huge := Nat.pow_le_pow_right (by decide : 0<2) (show 17 ≤ j by omega)
    have mpos : 0 < m := by obtain ⟨v,hv⟩ := odd; omega
    have mul := Nat.le_mul_of_pos_right (2^j) mpos
    omega
  let k : Fin 12 := ⟨j-5,by omega⟩
  have test := nonzero_high i k
  rw [show k.val+5=j by dsimp [k]; omega] at test
  obtain ⟨q,pq,hd,big,out,other⟩ := private_witness i j low upper test
  have qn : q ∣ n := by
    rcases pq.dvd_mul.mp (hd.trans (dyadic_successor_dvd c.perfect fact odd)) with h|h
    · have := Nat.le_of_dvd (by decide : 0<2) h; omega
    · exact h
  letI : Fact q.Prime := ⟨pq⟩
  have z := (CharP.cast_eq_zero_iff (ZMod q) q _).mpr hd
  push_cast at z
  have neg : (seed i : ZMod q)^(2^j) = -1 := eq_neg_of_add_eq_zero_left z
  have sqr : (seed i : ZMod q)^(2^(j+1))=1 := by rw [pow_succ,pow_mul,neg]; ring
  obtain ⟨v,hv⟩ := (show 2^(j+1) ∣ 131072 from pow_dvd_pow 2 (show j+1 ≤ 17 by omega))
  have one : (seed i : ZMod q)^131072=1 := by rw [hv,pow_mul,sqr,one_pow]
  have ge : 1 ≤ seed i^131072 := Nat.pow_pos (by have := (by decide : ∀ i, 0<seed i) i; omega)
  have own : q ∣ seed i^131072-1 := by
    apply (CharP.cast_eq_zero_iff (ZMod q) q _).mp
    rw [Nat.cast_sub ge,Nat.cast_pow,Nat.cast_one,one,sub_self]
  exact ⟨q,Nat.mem_primeFactors.mpr ⟨pq,qn,c.perfect.2.ne'⟩,big,out,own,other⟩

end Erdos1052.Fifth73
