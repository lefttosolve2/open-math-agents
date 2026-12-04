import OMAReductions.R_oeis_a097977_R1

-- Step oeis-a097977.R1.H1: hypothesis H1 of reduction oeis-a097977.R1
-- Explicit witnesses p = 2, 13, 67, 1151, 9277, 1616609; p + n factored into n distinct primes.

namespace OMAHelp_a2sf
lemma step {p m : ℕ} (hp : p.Prime) (hc : Nat.Coprime p m) (hm : Squarefree m) (hm0 : m ≠ 0) :
    Squarefree (p * m) ∧ (p * m).primeFactors = insert p m.primeFactors := by
  refine ⟨Nat.squarefree_mul_iff.mpr ⟨hc, hp.squarefree, hm⟩, ?_⟩
  rw [Nat.primeFactors_mul hp.ne_zero hm0, hp.primeFactors]
  rfl
lemma base {p : ℕ} (hp : p.Prime) : Squarefree p ∧ p.primeFactors = {p} :=
  ⟨hp.squarefree, hp.primeFactors⟩
end OMAHelp_a2sf

open OMAHelp_a2sf in
theorem OMA.solution : OMA.R_oeis_a097977_R1.H1 := by
  show ∀ n : ℕ, 1 ≤ n → n ≤ 6 → ∃ p : ℕ, p.Prime ∧ Squarefree (p + n) ∧ (p + n).primeFactors.card = n
  intro n h1 h2
  interval_cases n
  · refine ⟨2, by norm_num, ?_⟩
    show Squarefree 3 ∧ (3 : ℕ).primeFactors.card = 1
    obtain ⟨a, b⟩ := base (p := 3) (by norm_num)
    exact ⟨a, by rw [b]; rfl⟩
  · refine ⟨13, by norm_num, ?_⟩
    show Squarefree (3 * 5) ∧ (3 * 5 : ℕ).primeFactors.card = 2
    obtain ⟨a, b⟩ := base (p := 5) (by norm_num)
    obtain ⟨c, d⟩ := step (p := 3) (by norm_num) (by norm_num) a (by norm_num)
    exact ⟨c, by rw [d, b]; rfl⟩
  · refine ⟨67, by norm_num, ?_⟩
    show Squarefree (2 * (5 * 7)) ∧ (2 * (5 * 7) : ℕ).primeFactors.card = 3
    obtain ⟨a, b⟩ := base (p := 7) (by norm_num)
    obtain ⟨c, d⟩ := step (p := 5) (by norm_num) (by norm_num) a (by norm_num)
    obtain ⟨e, f⟩ := step (p := 2) (by norm_num) (by norm_num) c (by norm_num)
    exact ⟨e, by rw [f, d, b]; rfl⟩
  · refine ⟨1151, by norm_num, ?_⟩
    show Squarefree (3 * (5 * (7 * 11))) ∧ (3 * (5 * (7 * 11)) : ℕ).primeFactors.card = 4
    obtain ⟨a, b⟩ := base (p := 11) (by norm_num)
    obtain ⟨c, d⟩ := step (p := 7) (by norm_num) (by norm_num) a (by norm_num)
    obtain ⟨e, f⟩ := step (p := 5) (by norm_num) (by norm_num) c (by norm_num)
    obtain ⟨g, h⟩ := step (p := 3) (by norm_num) (by norm_num) e (by norm_num)
    exact ⟨g, by rw [h, f, d, b]; rfl⟩
  · refine ⟨9277, by norm_num, ?_⟩
    show Squarefree (2 * (3 * (7 * (13 * 17)))) ∧ (2 * (3 * (7 * (13 * 17))) : ℕ).primeFactors.card = 5
    obtain ⟨a, b⟩ := base (p := 17) (by norm_num)
    obtain ⟨c, d⟩ := step (p := 13) (by norm_num) (by norm_num) a (by norm_num)
    obtain ⟨e, f⟩ := step (p := 7) (by norm_num) (by norm_num) c (by norm_num)
    obtain ⟨g, h⟩ := step (p := 3) (by norm_num) (by norm_num) e (by norm_num)
    obtain ⟨i, j⟩ := step (p := 2) (by norm_num) (by norm_num) g (by norm_num)
    exact ⟨i, by rw [j, h, f, d, b]; rfl⟩
  · refine ⟨1616609, by norm_num, ?_⟩
    show Squarefree (5 * (7 * (11 * (13 * (17 * 19))))) ∧ (5 * (7 * (11 * (13 * (17 * 19)))) : ℕ).primeFactors.card = 6
    obtain ⟨a, b⟩ := base (p := 19) (by norm_num)
    obtain ⟨c, d⟩ := step (p := 17) (by norm_num) (by norm_num) a (by norm_num)
    obtain ⟨e, f⟩ := step (p := 13) (by norm_num) (by norm_num) c (by norm_num)
    obtain ⟨g, h⟩ := step (p := 11) (by norm_num) (by norm_num) e (by norm_num)
    obtain ⟨i, j⟩ := step (p := 7) (by norm_num) (by norm_num) g (by norm_num)
    obtain ⟨k, l⟩ := step (p := 5) (by norm_num) (by norm_num) i (by norm_num)
    exact ⟨k, by rw [l, j, h, f, d, b]; rfl⟩
