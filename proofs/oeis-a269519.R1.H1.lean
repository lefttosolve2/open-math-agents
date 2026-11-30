import OMAReductions.R_oeis_a269519_R1
import Mathlib

namespace A5A269519
open OMA.S_oeis_a269519

lemma exists_inClass_gt (n : ℕ) : ∃ p, n < p ∧ InClass p := by
  obtain ⟨p, hpn, hpp, hmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq n (q := 8) (a := 7)
    (by norm_num) (by norm_num [Int.isCoprime_iff_gcd_eq_one])
  refine ⟨p, hpn, hpp, ?_⟩
  have h := hmod
  unfold Int.ModEq at h
  omega

lemma exists_big_gap (M : ℕ) : ∃ p q, Adjacent p q ∧ M < q - p := by
  classical
  have hf1 : 1 ≤ (M + 8).factorial := Nat.factorial_pos _
  have hf2 : M + 8 ≤ (M + 8).factorial := Nat.self_le_factorial _
  have hcomp : ∀ i, 1 ≤ i → i ≤ M + 7 → ¬ ((M + 8).factorial + 1 + i).Prime := by
    intro i hi1 hi2 hp
    have hd : (i + 1) ∣ (M + 8).factorial + 1 + i := by
      have h1 : (i + 1) ∣ (M + 8).factorial := Nat.dvd_factorial (by omega) (by omega)
      have h2 : (M + 8).factorial + 1 + i = (M + 8).factorial + (i + 1) := by omega
      rw [h2]
      exact dvd_add h1 dvd_rfl
    rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
  have hex : ∃ q, (M + 8).factorial + 1 < q ∧ InClass q := exists_inClass_gt _
  have hq : (M + 8).factorial + 1 < Nat.find hex ∧ InClass (Nat.find hex) := Nat.find_spec hex
  have hqmin : ∀ r, r < Nat.find hex → ¬ ((M + 8).factorial + 1 < r ∧ InClass r) :=
    fun r hr ↦ Nat.find_min hex hr
  have hqbig : (M + 8).factorial + 1 + M < Nat.find hex := by
    by_contra h
    push_neg at h
    have he : (M + 8).factorial + 1 + (Nat.find hex - ((M + 8).factorial + 1)) = Nat.find hex := by
      omega
    exact hcomp (Nat.find hex - ((M + 8).factorial + 1)) (by omega) (by omega) (by rw [he]; exact hq.2.1)
  have h7 : InClass 7 := ⟨by norm_num, by norm_num⟩
  have hp : InClass (Nat.findGreatest InClass (Nat.find hex - 1)) :=
    Nat.findGreatest_spec (m := 7) (by omega) h7
  have hpq : Nat.findGreatest InClass (Nat.find hex - 1) ≤ Nat.find hex - 1 :=
    Nat.findGreatest_le _
  have hpX : Nat.findGreatest InClass (Nat.find hex - 1) ≤ (M + 8).factorial + 1 := by
    by_contra h
    push_neg at h
    exact hqmin _ (by omega) ⟨h, hp⟩
  refine ⟨Nat.findGreatest InClass (Nat.find hex - 1), Nat.find hex,
    ⟨hp, hq.2, by omega, fun r h1 h2 ↦ Nat.findGreatest_is_greatest h1 (by omega)⟩, by omega⟩

theorem records_infinite : {q : ℕ | RecordEnding q}.Infinite := by
  classical
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨B, hB⟩
  have hex' : ∃ q, ∃ p, Adjacent p q ∧ B < q - p := by
    obtain ⟨p, q, h⟩ := exists_big_gap B
    exact ⟨q, p, h⟩
  obtain ⟨p, hpq, hgap⟩ := Nat.find_spec hex'
  have hrec : RecordEnding (Nat.find hex') := by
    refine ⟨p, hpq, fun u v hv huv ↦ ?_⟩
    have hmin := Nat.find_min hex' hv
    push_neg at hmin
    have := hmin u huv
    omega
  have := hB hrec
  omega

end A5A269519

theorem OMA.solution : OMA.R_oeis_a269519_R1.H1 := A5A269519.records_infinite
