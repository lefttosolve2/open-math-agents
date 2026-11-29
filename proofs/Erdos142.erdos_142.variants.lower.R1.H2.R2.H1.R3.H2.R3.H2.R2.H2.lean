import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R3_H2_R2
import Mathlib


namespace OMA.Color12Master

private def col12 (r : Nat) : Nat :=
  match r % 12 with
  | 0 | 1 | 3 | 4 => 0
  | 5 | 6 | 8 | 9 => 1
  | _ => 2

private lemma col12_lt (r : Nat) : col12 r < 3 := by
  unfold col12
  have h : r % 12 < 12 := Nat.mod_lt r (by decide)
  interval_cases (r % 12) <;> decide

private lemma col12_no_3ap (a t : Nat)
    (h1 : col12 a = col12 (a + t))
    (h2 : col12 (a + t) = col12 (a + 2 * t)) : 12 ∣ t := by
  have hmod1 : (a + t) % 12 = (a % 12 + t % 12) % 12 := by omega
  have hmod2 : (a + 2 * t) % 12 = (a % 12 + 2 * (t % 12)) % 12 := by omega
  have hcol : ∀ x : Fin 12, ∀ y : Fin 12,
      col12 x.val = col12 ((x.val + y.val) % 12) →
      col12 ((x.val + y.val) % 12) = col12 ((x.val + 2 * y.val) % 12) → y.val = 0 := by
    decide
  have h0 : t % 12 = 0 := by
    apply hcol ⟨a % 12, Nat.mod_lt a (by decide)⟩ ⟨t % 12, Nat.mod_lt t (by decide)⟩
    · simpa only [col12, Nat.mod_mod, ← hmod1] using h1
    · simpa only [col12, Nat.mod_mod, ← hmod1, ← hmod2] using h2
  exact Nat.dvd_of_mod_eq_zero h0

private def buildCol : (k : Nat) → Nat → Fin (3 ^ k)
  | 0, _ => ⟨0, by norm_num⟩
  | k + 1, n =>
    let q := buildCol k (n / 12)
    let r := col12 n
    ⟨3 * q.val + r, by
      have hq := q.isLt
      have hr := col12_lt n
      rw [pow_succ']
      omega⟩

theorem color12_main : ∀ k : ℕ, ∃ c : ℕ → Fin (3 ^ k),
    ∀ a t : ℕ, c a = c (a + t) → c (a + t) = c (a + 2 * t) → 12 ^ k ∣ t := by
  intro k
  refine ⟨buildCol k, ?_⟩
  induction k with
  | zero => intro a t _ _; simp
  | succ k ih =>
    intro a t h1 h2
    have hv1 : 3 * (buildCol k (a / 12)).val + col12 a =
        3 * (buildCol k ((a + t) / 12)).val + col12 (a + t) := congrArg Fin.val h1
    have hv2 : 3 * (buildCol k ((a + t) / 12)).val + col12 (a + t) =
        3 * (buildCol k ((a + 2 * t) / 12)).val + col12 (a + 2 * t) := congrArg Fin.val h2
    have hr_a := col12_lt a
    have hr_at := col12_lt (a + t)
    have hr_a2t := col12_lt (a + 2 * t)
    have hrem1 : col12 a = col12 (a + t) := by omega
    have hrem2 : col12 (a + t) = col12 (a + 2 * t) := by omega
    have h12 : 12 ∣ t := col12_no_3ap a t hrem1 hrem2
    obtain ⟨t', rfl⟩ := h12
    have hq1 : buildCol k (a / 12) = buildCol k (a / 12 + t') := by
      apply Fin.ext
      have hd : (a + 12 * t') / 12 = a / 12 + t' := by omega
      rw [← hd]
      omega
    have hq2 : buildCol k (a / 12 + t') = buildCol k (a / 12 + 2 * t') := by
      apply Fin.ext
      have hd1 : (a + 12 * t') / 12 = a / 12 + t' := by omega
      have hd2 : (a + 2 * (12 * t')) / 12 = a / 12 + 2 * t' := by omega
      rw [← hd1, ← hd2]
      omega
    have hdiv := ih (a / 12) t' hq1 hq2
    rw [pow_succ']
    exact Nat.mul_dvd_mul_left 12 hdiv

end OMA.Color12Master


theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R3_H2_R2.H2 := OMA.Color12Master.color12_main
