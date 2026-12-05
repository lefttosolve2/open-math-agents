import OMAStatements.S_mo_151489
open scoped PowerSeries
open OMA.S_mo_151489
namespace OMAAux_S_mo_151489

theorem main_aux :
    let F : ℂ⟦X⟧ := PowerSeries.mk fun n => if n.Prime then 1 else 0
    ¬ ∃ P Q : Polynomial ℂ, Q.coeff 0 ≠ 0 ∧ (Q : ℂ⟦X⟧) * F = (P : ℂ⟦X⟧)  := by
  classical
  intro F ⟨P, Q, hQ, h⟩
  set d := Q.natDegree with hd
  set N0 := P.natDegree + d + 1 with hN0
  set a : ℕ → ℂ := fun n => if n.Prime then 1 else 0 with ha
  have rec_ : ∀ n, N0 ≤ n → Q.coeff 0 * a n + ∑ i ∈ Finset.range d, Q.coeff (i + 1) * a (n - (i + 1)) = 0 := by
    intro n hn
    have h1 := congrArg (PowerSeries.coeff n) h
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Polynomial.coeff_coe,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)] at h1
    simp only [Polynomial.coeff_coe, F, PowerSeries.coeff_mk] at h1
    have sub : Finset.range (d + 1) ⊆ Finset.range (n + 1) := Finset.range_mono (by omega)
    rw [← Finset.sum_subset sub (fun i _ hi => by
      rw [Finset.mem_range] at hi
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]), Finset.sum_range_succ'] at h1
    rw [add_comm]
    simpa [ha] using h1
  have inj : ∀ m n : ℕ, a m = a n → (m.Prime ↔ n.Prime) := by
    intro m n h
    simp only [ha] at h
    by_cases h1 : m.Prime <;> by_cases h2 : n.Prime <;> simp [h1, h2] at h ⊢
  let v : ℕ → (Fin d → Bool) := fun n i => decide (Nat.Prime (N0 + n + i.val))
  obtain ⟨x, y, hxy, hv⟩ := Finite.exists_ne_map_eq_of_infinite v
  have per : ∀ s t : ℕ, N0 ≤ s → N0 ≤ t → (∀ i < d, ((s + i).Prime ↔ (t + i).Prime)) →
      ∀ k, ((s + k).Prime ↔ (t + k).Prime) := by
    intro s t hs ht base k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases lt_or_ge k d with hk | hk
      · exact base k hk
      · apply inj
        have r1 := rec_ (s + k) (by omega)
        have r2 := rec_ (t + k) (by omega)
        have e : ∑ i ∈ Finset.range d, Q.coeff (i + 1) * a (s + k - (i + 1)) =
            ∑ i ∈ Finset.range d, Q.coeff (i + 1) * a (t + k - (i + 1)) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_range] at hi
          have e1 : s + k - (i + 1) = s + (k - (i + 1)) := by omega
          have e2 : t + k - (i + 1) = t + (k - (i + 1)) := by omega
          have := ih (k - (i + 1)) (by omega)
          rw [e1, e2]
          simp only [ha, this]
        rw [e] at r1
        exact mul_left_cancel₀ hQ (add_right_cancel (r1.trans r2.symm))
  have contra : ∀ s T : ℕ, N0 ≤ s → 0 < T → (∀ k, ((s + k).Prime ↔ (s + T + k).Prime)) → False := by
    intro s T hs hT hp
    obtain ⟨p, hps, pp⟩ := Nat.exists_infinite_primes s
    have all : ∀ j, (p + j * T).Prime := by
      intro j
      induction j with
      | zero => simpa using pp
      | succ j ih =>
        have e1 : s + (p + j * T - s) = p + j * T := by omega
        have e2 : s + T + (p + j * T - s) = p + (j + 1) * T := by
          rw [Nat.succ_mul]
          omega
        have := (hp (p + j * T - s)).mp (e1.symm ▸ ih)
        rwa [e2] at this
    have h1 := all p
    have e : p + p * T = p * (T + 1) := by ring
    rw [e] at h1
    exact Nat.not_prime_mul pp.one_lt.ne' (by omega) h1
  have base : ∀ i < d, ((N0 + x + i).Prime ↔ (N0 + y + i).Prime) := by
    intro i hi
    have := congrFun hv ⟨i, hi⟩
    exact decide_eq_decide.mp this
  rcases lt_or_gt_of_ne hxy with hlt | hlt
  · refine contra (N0 + x) (y - x) (by omega) (by omega) fun k => ?_
    have e : N0 + x + (y - x) = N0 + y := by omega
    rw [e]
    exact per _ _ (by omega) (by omega) base k
  · refine contra (N0 + y) (x - y) (by omega) (by omega) fun k => ?_
    have e : N0 + y + (x - y) = N0 + x := by omega
    rw [e]
    exact per _ _ (by omega) (by omega) (fun i hi => (base i hi).symm) k
end OMAAux_S_mo_151489

theorem OMA.solution : type_of% @OMA.S_mo_151489.main := by exact @OMAAux_S_mo_151489.main_aux
