import OMAReductions.R_Erdos18_erdos_18b_R3

-- Proof of Erdos18.erdos_18b.R3.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `Erdos18.erdos_18b.R3.H1`

Proves:
1. If every `r ∈ [1, n!]` is a sum of at most `K` distinct divisors of `n!`, then
   `Erdos18.practicalH n.factorial ≤ K`.
2. For all `n ≥ 1`, `Erdos18.practicalH (n + 1).factorial ≤ Erdos18.practicalH n.factorial + 1`,
   via Euclidean division by `n + 1` (`r = q * (n + 1) + rem`, `0 ≤ rem < n + 1`): scaling any
   optimal divisor representation of `q` by `(n + 1)` yields distinct divisors `≥ n + 1` of
   `(n + 1)!`, leaving at most one single divisor `rem ∈ [1, n]` disjoint from all of them.
-/

namespace OMA.P_Erdos18_erdos_18b_R3_H1

open Finset

lemma practicalH_le_of_rep (n K : ℕ)
    (hrep : ∀ r ∈ Finset.Icc 1 n.factorial,
      ∃ S : Finset ℕ, S ⊆ n.factorial.divisors ∧ S.card ≤ K ∧ ∑ d ∈ S, d = r) :
    Erdos18.practicalH n.factorial ≤ K := by
  unfold Erdos18.practicalH
  refine Finset.sup_le fun r hr => ?_
  obtain ⟨S, hSsub, hScard, hSsum⟩ := hrep r hr
  have hmem : S.card ∈ {k | ∃ D : Finset ℕ, D ⊆ n.factorial.divisors ∧ D.card = k ∧
      r ∈ subsetSums (D : Set ℕ)} :=
    ⟨S, hSsub, rfl, S, by simp, by simpa [id] using hSsum.symm⟩
  exact (Nat.sInf_le hmem).trans hScard

lemma exists_rep_of_le_practicalH (n r : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ n.factorial) :
    ∃ S : Finset ℕ, S ⊆ n.factorial.divisors ∧ S.card ≤ Erdos18.practicalH n.factorial ∧
      ∑ d ∈ S, d = r := by
  have hmem_Icc : r ∈ Finset.Icc 1 n.factorial := Finset.mem_Icc.mpr ⟨hr1, hrn⟩
  let A : Set ℕ := {k | ∃ D : Finset ℕ, D ⊆ n.factorial.divisors ∧ D.card = k ∧
    r ∈ subsetSums (D : Set ℕ)}
  have hne : A.Nonempty :=
    ⟨n.factorial.divisors.card, n.factorial.divisors, Finset.Subset.refl _, rfl,
      Erdos18.factorial_isPractical n r hrn⟩
  have hinf_mem : sInf A ∈ A := Nat.sInf_mem hne
  obtain ⟨D, hDsub, hDcard, B, hBsub, hBsum⟩ := hinf_mem
  have hBsubD : B ⊆ D := Finset.coe_subset.mp hBsub
  have hBcard : B.card ≤ Erdos18.practicalH n.factorial := by
    calc B.card ≤ D.card := Finset.card_le_card hBsubD
      _ = sInf A := hDcard
      _ ≤ Erdos18.practicalH n.factorial := Finset.le_sup (f := fun m => sInf {k | ∃ D : Finset ℕ,
            D ⊆ n.factorial.divisors ∧ D.card = k ∧ m ∈ subsetSums (D : Set ℕ)}) hmem_Icc
  exact ⟨B, hBsubD.trans hDsub, hBcard, by simpa [id] using hBsum.symm⟩

lemma practicalH_factorial_succ_le (n : ℕ) (hn : 1 ≤ n) :
    Erdos18.practicalH (n + 1).factorial ≤ Erdos18.practicalH n.factorial + 1 := by
  apply practicalH_le_of_rep (n + 1) (Erdos18.practicalH n.factorial + 1)
  intro r hr
  obtain ⟨hr1, hr_le⟩ := Finset.mem_Icc.mp hr
  set q := r / (n + 1)
  set rem := r % (n + 1)
  have hdiv : (n + 1) * q + rem = r := Nat.div_add_mod r (n + 1)
  have hrem_lt : rem < n + 1 := Nat.mod_lt r (Nat.succ_pos n)
  have hq_le : q ≤ n.factorial := by
    rw [Nat.factorial_succ] at hr_le
    exact Nat.div_le_of_le_mul hr_le
  by_cases hq0 : q = 0
  · have hrem_eq : rem = r := by
      rw [hq0, mul_zero, zero_add] at hdiv
      exact hdiv
    refine ⟨{r}, ?_, by simp, by simp⟩
    intro x hx
    rw [Finset.mem_singleton.mp hx]
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_factorial hr1 (by omega), Nat.factorial_ne_zero _⟩
  · obtain ⟨S, hSsub, hScard, hSsum⟩ := exists_rep_of_le_practicalH n q (Nat.pos_of_ne_zero hq0) hq_le
    let S' : Finset ℕ := S.image (· * (n + 1))
    have hS'_sub : S' ⊆ (n + 1).factorial.divisors := by
      intro x hx
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
      refine Nat.mem_divisors.mpr ⟨?_, Nat.factorial_ne_zero _⟩
      rw [mul_comm, Nat.factorial_succ]
      exact mul_dvd_mul_left (n + 1) (Nat.dvd_of_mem_divisors (hSsub hd))
    have hS'_card : S'.card = S.card :=
      Finset.card_image_of_injective S (fun a b h => mul_right_cancel₀ (by omega) h)
    have hS'_sum : ∑ x ∈ S', x = (n + 1) * q := by
      rw [Finset.sum_image (fun a _ b _ h => mul_right_cancel₀ (by omega) h)]
      calc ∑ d ∈ S, d * (n + 1) = (∑ d ∈ S, d) * (n + 1) := (Finset.sum_mul S _ _).symm
        _ = (n + 1) * q := by rw [hSsum, mul_comm]
    by_cases hrem0 : rem = 0
    · exact ⟨S', hS'_sub, by omega, by omega⟩
    · have hnot : rem ∉ S' := by
        intro hmem
        obtain ⟨d, hd, hd_eq⟩ := Finset.mem_image.mp hmem
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors (hSsub hd)
        have hge : n + 1 ≤ d * (n + 1) := Nat.le_mul_of_pos_left (n + 1) hd_pos
        omega
      refine ⟨insert rem S', ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxS'
        · exact Nat.mem_divisors.mpr
            ⟨Nat.dvd_factorial (by omega) (by omega), Nat.factorial_ne_zero _⟩
        · exact hS'_sub hxS'
      · rw [Finset.card_insert_of_notMem hnot, hS'_card]
        omega
      · rw [Finset.sum_insert hnot, hS'_sum]
        omega

end OMA.P_Erdos18_erdos_18b_R3_H1

theorem OMA.solution : OMA.R_Erdos18_erdos_18b_R3.H1 :=
  ⟨OMA.P_Erdos18_erdos_18b_R3_H1.practicalH_le_of_rep,
   OMA.P_Erdos18_erdos_18b_R3_H1.practicalH_factorial_succ_le⟩
