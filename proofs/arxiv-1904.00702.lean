import OMAStatements.S_arxiv_1904_00702

namespace D8Sparse
open Polynomial

noncomputable def euler (p : ℂ[X]) (k : ℕ) : ℂ[X] :=
  X*p.derivative-C (k : ℂ)*p

lemma coeff_euler (p : ℂ[X]) (k j : ℕ) :
    (euler p k).coeff j=p.coeff j*((j : ℂ)-(k : ℂ)) := by
  cases j with
  | zero => simp [euler] <;> ring
  | succ j =>
    simp only [euler,coeff_sub,coeff_X_mul,coeff_derivative,coeff_C_mul,Nat.cast_add,Nat.cast_one]
    ring

lemma support_euler (p : ℂ[X]) (k : ℕ) : (euler p k).support=p.support.erase k := by
  classical
  ext j
  simp only [mem_support_iff,coeff_euler,mul_ne_zero_iff,sub_ne_zero,ne_eq,Nat.cast_inj,
    Finset.mem_erase]
  tauto

lemma support_card_gt_one (p : ℂ[X]) (z : ℂ) (hp : p ≠ 0) (hz : z ≠ 0)
    (hr : p.IsRoot z) : 1 < p.support.card := by
  by_contra hn
  obtain ⟨k,a,he⟩ := card_support_le_one_iff_monomial.1 (by omega : p.support.card ≤ 1)
  subst p
  have ha : a ≠ 0 := by
    intro h
    apply hp
    simp [h]
  have hev : a*z^k=0 := by simpa only [IsRoot,eval_monomial] using hr
  exact (mul_ne_zero ha (pow_ne_zero k hz)) hev

lemma euler_multiplicity (p : ℂ[X]) (k : ℕ) (z : ℂ) (hL : euler p k ≠ 0) :
    p.rootMultiplicity z-1 ≤ (euler p k).rootMultiplicity z := by
  apply (le_rootMultiplicity_iff hL).2
  have hd : (X-C z)^(p.rootMultiplicity z-1) ∣ p.derivative :=
    (pow_dvd_pow _ (rootMultiplicity_sub_one_le_derivative_rootMultiplicity p z)).trans
      (pow_rootMultiplicity_dvd p.derivative z)
  have hp : (X-C z)^(p.rootMultiplicity z-1) ∣ p :=
    (pow_dvd_pow _ (Nat.sub_le _ _)).trans (pow_rootMultiplicity_dvd p z)
  exact dvd_sub (dvd_mul_of_dvd_right hd X) (dvd_mul_of_dvd_right hp (C (k : ℂ)))

lemma sparse_bound (z : ℂ) (hz : z ≠ 0) :
    ∀ n : ℕ,∀ p : ℂ[X],p.support.card=n → p ≠ 0 → p.rootMultiplicity z < p.support.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p hn hp
    have hs : p.support.Nonempty := support_nonempty.2 hp
    have hpos : 0 < p.support.card := Finset.card_pos.2 hs
    by_cases hr : p.IsRoot z
    · have htwo := support_card_gt_one p z hp hz hr
      obtain ⟨k,hk⟩ := hs
      have hcard : (euler p k).support.card=p.support.card-1 := by
        rw [support_euler,Finset.card_erase_of_mem hk]
      have hL : euler p k ≠ 0 := by
        intro hzero
        have hzcard : (euler p k).support.card=0 := by simp [hzero]
        omega
      have hlt : (euler p k).support.card < n := by omega
      have hih := ih _ hlt (euler p k) rfl hL
      have hmul := euler_multiplicity p k z hL
      have hm : 0 < p.rootMultiplicity z := (rootMultiplicity_pos hp).2 hr
      omega
    · simpa only [rootMultiplicity_eq_zero hr] using hpos

lemma whole : ∀ (p : ℂ[X]) (z : ℂ),p ≠ 0 → z ≠ 0 → p.IsRoot z →
    p.rootMultiplicity z ≤ p.support.card-1 := by
  intro p z hp hz hr
  have h := sparse_bound z hz p.support.card p rfl hp
  omega

end D8Sparse

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_00702.main := D8Sparse.whole
