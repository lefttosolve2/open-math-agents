import OMAReductions.R_Erdos396_erdos_396_R2
/-! A moving cutoff in each smooth arithmetic progression. The large-prime
condition involves only the digits of the individual cofactor. Uses the
offset argument and Kummer digit observation from the 18-term study and
the progression formulation of the parent. -/
namespace OMA.R_Erdos396_erdos_396_R2_H2_R1
open Finset

/-- Medium primes spoil at most a prescribed fraction of the progression,
uniformly in its multiplier. -/
def H1 : Prop := ∀ k B M d T : ℕ, k < B → k+1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) → 66 ≤ d →
    ∃ E : Finset ℕ, (256*d)*E.card ≤ (k+1)*T ∧
      ∀ t < T, ∀ p : ℕ, p.Prime → B < p → p^d ≤ T →
        let n := M*(t+1)-1
        p ∣ n.descFactorial (k+1) → ¬ p ∣ n.centralBinom → t ∈ E

/-- A density question about upper-half base-p digits of large-prime cofactors. -/
def H2 : Prop := ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ 2*k < B ∧
    ∀ M : ℕ, k+1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ H : Finset ℕ, H ⊆ range T ∧
      (k+1)*(T/B + Nat.sqrt (M*T) + 1) + (k+1)*T/(256*(B+66)) < H.card ∧
      ∀ t ∈ H, ∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p → T < p^(B+66) →
        let n := M*(t+1)-1
        p ∣ n-i → ∃ j : ℕ, (p+1)/2 ≤ ((n-i)/p)/p^j%p


theorem low_digit {n p : ℕ} (hp : p.Prime) (no : ¬p ∣ n.centralBinom) (j : ℕ) :
    n/p^j%p < (p+1)/2 := by
  by_contra! big
  have hzero : n.centralBinom.factorization p=0 :=
    by by_contra nz; exact no (Nat.dvd_of_factorization_pos nz)
  let B:=Nat.log p (n+n)+j+2
  rw [Nat.centralBinom_eq_two_mul_choose,two_mul,Nat.factorization_choose' hp (show Nat.log p (n+n)<B by dsimp [B];omega)] at hzero
  have partialSum:=Nat.div_mul_le_self (n%p^(j+1)) (p^j)
  have eq : n%p^(j+1)/p^j=n/p^j%p := by rw [pow_succ,Nat.mod_mul_right_div_self]
  rw [eq] at partialSum
  have h := Nat.mul_le_mul_right (p^j) (show p ≤ n/p^j%p+n/p^j%p by omega)
  rw [←pow_succ',Nat.add_mul] at h
  have mem : j+1 ∈ (Ico 1 B).filter (fun i => p^i ≤ n%p^i+n%p^i) :=
    mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by dsimp [B];omega⟩,by omega⟩
  have := card_pos.mpr ⟨_,mem⟩
  omega

theorem divisor_offset {p n : ℕ} (hp : p.Prime) (w : ℕ) (h : p ∣ n.descFactorial w) :
    ∃ i < w, p ∣ n-i := by
  induction w with
  | zero => exact (hp.not_dvd_one (by simpa using h)).elim
  | succ w ih =>
    rw [Nat.descFactorial_succ] at h
    rcases hp.dvd_mul.mp h with last|prev
    · exact ⟨w,by omega,last⟩
    · obtain ⟨i,hi,hd⟩:=ih prev
      exact ⟨i,by omega,hd⟩


theorem carry_from_cofactor {n i p : ℕ} (hp : p.Prime) (hi : i < p) (fit : i ≤ n)
    (hd : p ∣ n-i) (hit : ∃ j : ℕ, (p+1)/2 ≤ ((n-i)/p)/p^j%p) : p ∣ n.centralBinom := by
  obtain ⟨q,hq⟩ := hd
  have eq : n=i+p*q := by omega
  have dn : n/p=q := by rw [eq,Nat.add_mul_div_left _ _ hp.pos,Nat.div_eq_of_lt hi,zero_add]
  have di : (n-i)/p=q := by rw [hq,Nat.mul_div_cancel_left _ hp.pos]
  obtain ⟨j,hj⟩ := hit
  rw [di,←dn,Nat.div_div_eq_div_mul,←pow_succ'] at hj
  by_contra no
  exact (Nat.not_lt_of_ge hj) (low_digit hp no (j+1))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2.H2 := by
  classical
  intro small large k
  obtain ⟨B,hB,hk,good⟩ := large k
  refine ⟨B,hB,by omega,?_⟩
  intro M hM hsm
  obtain ⟨T,H,subset,many,word⟩ := good M hM hsm
  obtain ⟨E,cap,cover⟩ := small k B M (B+66) T (by omega) hM hsm (by omega)
  have cap' : E.card ≤ (k+1)*T/(256*(B+66)) :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa only [Nat.mul_comm E.card] using cap)
  refine ⟨T,H \ E,fun t ht => subset (mem_sdiff.mp ht).1,?_,?_⟩
  · have hcard := card_sdiff_add_card_inter H E
    have hle : (H ∩ E).card ≤ E.card := card_le_card inter_subset_right
    omega
  · intro t ht p hp pB
    dsimp only
    intro dv
    obtain ⟨hH,hE⟩ := mem_sdiff.mp ht
    have htT := mem_range.mp (subset hH)
    by_cases cut : p^(B+66) ≤ T
    · by_contra no
      exact hE (cover t htT p hp pB cut dv no)
    obtain ⟨i,hi,di⟩ := divisor_offset hp (k+1) dv
    have base : M ≤ M*(t+1) := Nat.le_mul_of_pos_right _ (by omega)
    exact carry_from_cofactor hp (by omega) (by omega) di
      (word t hH i (by omega) p hp pB (by omega) di)
end OMA.R_Erdos396_erdos_396_R2_H2_R1
