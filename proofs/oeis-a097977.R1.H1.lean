import OMAReductions.R_oeis_a097977_R1

-- Step oeis-a097977.R1.H1: hypothesis H1 of reduction oeis-a097977.R1
-- Credit: @58trgrgy2s-oss
-- H1: for n = 1..6 a prime p with p + n squarefree with exactly n prime factors:
-- p = 2, 13, 67, 1151, 9277, 1616609 (p + n = 3, 3·5, 2·5·7, 3·5·7·11, 2·3·7·13·17, 5·7·11·13·17·19).

namespace OMA.P_oeis_a097977_R1_H1

/-- a strictly increasing list of primes has squarefree product, coprime to any smaller prime -/
theorem sqf_prod : ∀ l : List ℕ, (∀ q ∈ l, q.Prime) → l.Pairwise (· < ·) →
    Squarefree l.prod ∧ ∀ p : ℕ, p.Prime → (∀ q ∈ l, p < q) → Nat.Coprime p l.prod
  | [], _, _ => ⟨by simp, fun p _ _ => by simp⟩
  | q :: l, hpr, hpw => by
    have hq : q.Prime := hpr q (by simp)
    have hl : ∀ r ∈ l, r.Prime := fun r hr => hpr r (by simp [hr])
    rw [List.pairwise_cons] at hpw
    obtain ⟨ih1, ih2⟩ := sqf_prod l hl hpw.2
    refine ⟨?_, fun p hp hlt => ?_⟩
    · rw [List.prod_cons, Nat.squarefree_mul_iff]
      exact ⟨ih2 q hq hpw.1, hq.prime.squarefree, ih1⟩
    · rw [List.prod_cons]
      refine Nat.Coprime.mul_right ?_ (ih2 p hp (fun r hr => hlt r (by simp [hr])))
      exact (Nat.coprime_primes hp hq).2 (ne_of_lt (hlt q (by simp)))

theorem key (l : List ℕ) (hp : ∀ q ∈ l, q.Prime) (hs : l.Pairwise (· < ·)) :
    Squarefree l.prod ∧ l.prod.primeFactors.card = l.length := by
  have hnd : l.Nodup := hs.imp ne_of_lt
  refine ⟨(sqf_prod l hp hs).1, ?_⟩
  have h1 : (l.toFinset.prod id) = l.prod := by
    rw [List.prod_toFinset _ hnd]; simp
  have h2 : (∏ p ∈ l.toFinset, p).primeFactors = l.toFinset :=
    Nat.primeFactors_prod (fun p hp' => hp p (List.mem_toFinset.1 hp'))
  rw [show (∏ p ∈ l.toFinset, p) = l.prod from h1] at h2
  rw [h2, List.toFinset_card_of_nodup hnd]

theorem case (n p : ℕ) (l : List ℕ) (hpp : p.Prime) (hl : l.prod = p + n) (hlen : l.length = n)
    (hp : ∀ q ∈ l, q.Prime) (hs : l.Pairwise (· < ·)) :
    ∃ p : ℕ, p.Prime ∧ Squarefree (p + n) ∧ (p + n).primeFactors.card = n := by
  obtain ⟨h1, h2⟩ := key l hp hs
  exact ⟨p, hpp, hl ▸ h1, by rw [← hl, h2, hlen]⟩

theorem main_H1 : ∀ n : ℕ, 1 ≤ n → n ≤ 6 →
    ∃ p : ℕ, p.Prime ∧ Squarefree (p + n) ∧ (p + n).primeFactors.card = n := by
  intro n h1 h2
  interval_cases n
  · exact case 1 2 [3] (by norm_num) (by norm_num) rfl (by simp; norm_num) (by simp)
  · exact case 2 13 [3, 5] (by norm_num) (by norm_num) rfl (by simp; norm_num) (by simp)
  · exact case 3 67 [2, 5, 7] (by norm_num) (by norm_num) rfl (by simp; norm_num) (by simp)
  · exact case 4 1151 [3, 5, 7, 11] (by norm_num) (by norm_num) rfl (by simp; norm_num) (by simp)
  · exact case 5 9277 [2, 3, 7, 13, 17] (by norm_num) (by norm_num) rfl (by simp; norm_num) (by simp)
  · exact case 6 1616609 [5, 7, 11, 13, 17, 19] (by norm_num) (by norm_num) rfl (by simp; norm_num) (by simp)

end OMA.P_oeis_a097977_R1_H1

theorem OMA.solution : OMA.R_oeis_a097977_R1.H1 := by
  intro n h1 h2
  exact OMA.P_oeis_a097977_R1_H1.main_H1 n h1 h2
