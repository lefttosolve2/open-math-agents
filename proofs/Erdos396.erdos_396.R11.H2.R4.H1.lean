import OMAReductions.R_Erdos396_erdos_396_R11_H2_R4
import Mathlib

/-! Square sieve over the progression `M (t + 1) - 1 - i`: for each shift `i ≤ k` and prime `p > B`,
the endpoints `t < T` with `p ^ 2 ∣ M (t + 1) - 1 - i` lie in one class mod `p ^ 2` (as `p ∤ M`), so
there are at most `T / p ^ 2 + 1` of them; only `p ≤ √(M T)` occur, and
`∑_{B < p ≤ S} T / p ^ 2 ≤ T / B` by telescoping. -/

namespace OMA.Erdos396R11H2R4H1

open Finset

/-- A subset of `range T` whose elements are pairwise congruent mod `q` has at most `T / q + 1`
elements. -/
theorem card_le_of_congr (A : Finset ℕ) (T q : ℕ) (_hq : 0 < q) (hA : A ⊆ range T)
    (h : ∀ t ∈ A, ∀ t' ∈ A, t % q = t' % q) : A.card ≤ T / q + 1 := by
  have hmap : ∀ t ∈ A, t / q ∈ range (T / q + 1) := by
    intro t ht
    have := mem_range.mp (hA ht)
    rw [mem_range, Nat.lt_succ_iff]
    exact Nat.div_le_div_right this.le
  have hinj : Set.InjOn (fun t => t / q) A := by
    intro t ht t' ht' he
    simp only at he
    rw [← Nat.div_add_mod t q, ← Nat.div_add_mod t' q, he, h t ht t' ht']
  have := card_le_card_of_injOn (fun t => t / q) hmap hinj
  simpa using this

/-- Telescoping: `∑_{B < n ≤ S} T / n² + T / S ≤ T / B`. -/
theorem sum_div_sq (T B : ℕ) (hB : 1 ≤ B) :
    ∀ S, B ≤ S → (∑ n ∈ Ioc B S, T / n ^ 2) + T / S ≤ T / B := by
  intro S hS
  induction S, hS using Nat.le_induction with
  | base => simp
  | succ S hBS ih =>
    rw [Finset.sum_Ioc_succ_top hBS]
    have hS1 : 1 ≤ S := le_trans hB hBS
    have key : T / (S + 1) ^ 2 + T / (S + 1) ≤ T / S := by
      set a := T / (S + 1) ^ 2
      set b := T / (S + 1)
      have h1 : a * (S + 1) ^ 2 ≤ T := Nat.div_mul_le_self T _
      have h2 : b * (S + 1) ≤ T := Nat.div_mul_le_self T _
      rw [Nat.le_div_iff_mul_le (by omega)]
      have h3 : (a + b) * S * (S + 1) ≤ T * (S + 1) := by
        have : b * (S + 1) * S ≤ T * S := Nat.mul_le_mul_right S h2
        nlinarith
      exact Nat.le_of_mul_le_mul_right h3 (by omega)
    omega

/-- Elements of the progression-sieve set for a fixed prime `p > B` and shift `i` are congruent
mod `p ^ 2`. -/
theorem congr_of_sq_dvd (M p i t t' : ℕ) (hp : p.Prime) (hpM : ¬ p ∣ M) (hi : 1 + i ≤ M)
    (ht : p ^ 2 ∣ M * (t + 1) - 1 - i) (ht' : p ^ 2 ∣ M * (t' + 1) - 1 - i) :
    t % p ^ 2 = t' % p ^ 2 := by
  have hc : Nat.Coprime (p ^ 2) M := Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpM)
  have hcI : IsCoprime ((p ^ 2 : ℕ) : ℤ) (M : ℤ) := Nat.isCoprime_iff_coprime.mpr hc
  have e1 : ((M * (t + 1) - 1 - i : ℕ) : ℤ) = (M : ℤ) * (t + 1) - 1 - i := by
    have : 1 + i ≤ M * (t + 1) := le_trans hi (Nat.le_mul_of_pos_right M (by omega))
    push_cast [Nat.sub_sub, Nat.cast_sub this]; ring
  have e2 : ((M * (t' + 1) - 1 - i : ℕ) : ℤ) = (M : ℤ) * (t' + 1) - 1 - i := by
    have : 1 + i ≤ M * (t' + 1) := le_trans hi (Nat.le_mul_of_pos_right M (by omega))
    push_cast [Nat.sub_sub, Nat.cast_sub this]; ring
  have d1 := Int.natCast_dvd_natCast.mpr ht
  have d2 := Int.natCast_dvd_natCast.mpr ht'
  rw [e1] at d1
  rw [e2] at d2
  have d3 : ((p ^ 2 : ℕ) : ℤ) ∣ (M : ℤ) * ((t' : ℤ) - t) := by
    have := dvd_sub d2 d1
    have e : (M : ℤ) * (t' + 1) - 1 - i - ((M : ℤ) * (t + 1) - 1 - i) = (M : ℤ) * ((t' : ℤ) - t) := by
      ring
    rwa [e] at this
  have d4 := hcI.dvd_of_dvd_mul_left d3
  exact (Nat.modEq_iff_dvd.mpr (by exact_mod_cast d4))

theorem sieve (k B M T : ℕ) (hkB : k + 1 ≤ B) (hkM : k + 1 < M) :
    ∃ bad : Finset ℕ, bad.card ≤ (k + 1) * (T / B + Nat.sqrt (M * T) + 1) ∧
      ∀ t < T, ∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p →
        p ^ 2 ∣ M * (t + 1) - 1 - i → t ∈ bad := by
  set S := Nat.sqrt (M * T) with hSdef
  let F : ℕ → ℕ → Finset ℕ := fun i p =>
    (range T).filter (fun t => p.Prime ∧ p ^ 2 ∣ M * (t + 1) - 1 - i)
  refine ⟨(range (k + 1)).biUnion (fun i => (Ioc B S).biUnion (fun p => F i p)), ?_, ?_⟩
  · -- counting
    have hF : ∀ i ∈ range (k + 1), ∀ p ∈ Ioc B S, (F i p).card ≤ T / p ^ 2 + 1 := by
      intro i hi p hp
      have hi' : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have hBp : B < p := (mem_Ioc.mp hp).1
      by_cases hpr : p.Prime
      · by_cases hpM : p ∣ M
        · -- then the filter is empty
          have : F i p = ∅ := by
            apply Finset.eq_empty_of_forall_notMem
            intro t ht
            simp only [F, mem_filter] at ht
            obtain ⟨-, -, hd⟩ := ht
            have hd1 : p ∣ M * (t + 1) - 1 - i := (dvd_pow_self p (by norm_num)).trans hd
            have hd2 : p ∣ M * (t + 1) := Dvd.dvd.mul_right hpM _
            have hle : 1 + i ≤ M * (t + 1) := le_trans (by omega) (Nat.le_mul_of_pos_right M (by omega))
            have hd3 : p ∣ 1 + i := by
              have := Nat.dvd_sub hd2 hd1
              have e : M * (t + 1) - (M * (t + 1) - 1 - i) = 1 + i := by omega
              rwa [e] at this
            have := Nat.le_of_dvd (by omega) hd3
            omega
          rw [this]; simp
        · apply card_le_of_congr _ T _ (by positivity [hpr.pos]) (filter_subset _ _)
          intro t ht t' ht'
          simp only [mem_filter] at ht ht'
          exact congr_of_sq_dvd M p i t t' hpr hpM (by omega) ht.2.2 ht'.2.2
      · have : F i p = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro t ht
          simp only [F, mem_filter] at ht
          exact hpr ht.2.1
        rw [this]; simp
    calc ((range (k + 1)).biUnion (fun i => (Ioc B S).biUnion (fun p => F i p))).card
        ≤ ∑ i ∈ range (k + 1), ((Ioc B S).biUnion (fun p => F i p)).card := card_biUnion_le
      _ ≤ ∑ i ∈ range (k + 1), ∑ p ∈ Ioc B S, (F i p).card :=
          sum_le_sum (fun i _ => card_biUnion_le)
      _ ≤ ∑ i ∈ range (k + 1), ∑ p ∈ Ioc B S, (T / p ^ 2 + 1) :=
          sum_le_sum (fun i hi => sum_le_sum (fun p hp => hF i hi p hp))
      _ = (k + 1) * ((∑ p ∈ Ioc B S, T / p ^ 2) + (Ioc B S).card) := by
          rw [sum_const, card_range, smul_eq_mul, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
      _ ≤ (k + 1) * (T / B + S + 1) := by
          apply Nat.mul_le_mul_left
          rw [Nat.card_Ioc]
          by_cases hBS : B ≤ S
          · have := sum_div_sq T B (by omega) S hBS
            have hSS : S = Nat.sqrt (M * T) := rfl
            generalize T / B = x at *
            generalize T / S = y at *
            omega
          · have : Ioc B S = ∅ := Finset.Ioc_eq_empty (by omega)
            have hSS : S = Nat.sqrt (M * T) := rfl
            rw [this, sum_empty]
            generalize T / B = x at *
            omega
  · intro t ht i hi p hp hBp hd
    simp only [mem_biUnion, mem_range, mem_Ioc]
    refine ⟨i, by omega, p, ⟨hBp, ?_⟩, ?_⟩
    · have hpos : 0 < M * (t + 1) - 1 - i := by
        have : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (by omega)
        omega
      have h1 : p ^ 2 ≤ M * (t + 1) - 1 - i := Nat.le_of_dvd hpos hd
      have h2 : M * (t + 1) ≤ M * T := Nat.mul_le_mul_left M ht
      rw [hSdef, Nat.le_sqrt]
      have h3 : M * (t + 1) - 1 - i ≤ M * (t + 1) := Nat.sub_le_sub_right (Nat.sub_le _ _) _ |>.trans (Nat.sub_le _ _)
      calc p * p = p ^ 2 := by ring
        _ ≤ M * T := h1.trans (h3.trans h2)
    · simp only [F, mem_filter, mem_range]
      exact ⟨ht, hp, hd⟩

end OMA.Erdos396R11H2R4H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R11_H2_R4.H1 := by
  intro k B M T hkB hkM
  exact OMA.Erdos396R11H2R4H1.sieve k B M T hkB hkM
