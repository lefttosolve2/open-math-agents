import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H2_R2_H1_R2_H2_R1
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R1.H2.R2.H1.R2.H2.R1.H2
-/

namespace OMA.Proof_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2

private def col1 (n : ℕ) : Fin 3 :=
  match n % 12 with
  | 0 | 1 | 3 | 4 => 0
  | 2 | 5 | 6 | 9 => 1
  | _ => 2

private lemma col1_mod (n : ℕ) : col1 n = col1 (n % 12) := by
  simp [col1, Nat.mod_mod]

private lemma col1_no_ap_fin : ∀ a t : Fin 12,
    col1 a.val = col1 (a.val + t.val) →
    col1 (a.val + t.val) = col1 (a.val + 2 * t.val) → t.val = 0 := by
  decide

private lemma col1_no_ap (a t : ℕ) (h1 : col1 a = col1 (a + t))
    (h2 : col1 (a + t) = col1 (a + 2 * t)) : 12 ∣ t := by
  have ha : a % 12 < 12 := Nat.mod_lt a (by norm_num)
  have ht : t % 12 < 12 := Nat.mod_lt t (by norm_num)
  have h1' : col1 (a % 12) = col1 (a % 12 + t % 12) := by
    rw [← col1_mod a, h1, col1_mod (a + t), Nat.add_mod, ← col1_mod]
  have h2' : col1 (a % 12 + t % 12) = col1 (a % 12 + 2 * (t % 12)) := by
    have hL : col1 (a % 12 + t % 12) = col1 (a + t) := by
      rw [col1_mod (a % 12 + t % 12), ← Nat.add_mod, ← col1_mod]
    have hR : col1 (a % 12 + 2 * (t % 12)) = col1 (a + 2 * t) := by
      rw [col1_mod (a % 12 + 2 * (t % 12)), col1_mod (a + 2 * t)]
      congr 1
      omega
    rw [hL, hR]
    exact h2
  have h0 : t % 12 = 0 := col1_no_ap_fin ⟨a % 12, ha⟩ ⟨t % 12, ht⟩ h1' h2'
  exact Nat.dvd_of_mod_eq_zero h0

private lemma main_proof : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H2_R2_H1_R2_H2_R1.H2 := by
  intro k
  induction k with
  | zero =>
    refine ⟨fun _ => ⟨0, by norm_num⟩, fun a t _ _ => by simp⟩
  | succ k ih =>
    obtain ⟨ck, hck⟩ := ih
    refine ⟨fun n => ⟨(ck (n / 12)).val * 3 + (col1 n).val, by
      have h1 := (ck (n / 12)).isLt
      have h2 := (col1 n).isLt
      have hpow : 3 ^ (k + 1) = 3 ^ k * 3 := by rw [pow_succ]
      omega⟩, fun a t h1 h2 => ?_⟩
    have hv1 : (ck (a / 12)).val * 3 + (col1 a).val =
        (ck ((a + t) / 12)).val * 3 + (col1 (a + t)).val := congr_arg Fin.val h1
    have hv2 : (ck ((a + t) / 12)).val * 3 + (col1 (a + t)).val =
        (ck ((a + 2 * t) / 12)).val * 3 + (col1 (a + 2 * t)).val := congr_arg Fin.val h2
    have hc1 : col1 a = col1 (a + t) := Fin.ext (by
      have := (col1 a).isLt; have := (col1 (a + t)).isLt; omega)
    have hc2 : col1 (a + t) = col1 (a + 2 * t) := Fin.ext (by
      have := (col1 (a + t)).isLt; have := (col1 (a + 2 * t)).isLt; omega)
    have h12 : 12 ∣ t := col1_no_ap a t hc1 hc2
    rcases h12 with ⟨t', rfl⟩
    have hd1 : (a + 12 * t') / 12 = a / 12 + t' := by omega
    have hd2 : (a + 2 * (12 * t')) / 12 = a / 12 + 2 * t' := by omega
    rw [hd1] at hv1 hv2
    rw [hd2] at hv2
    have hk1 : ck (a / 12) = ck (a / 12 + t') := Fin.ext (by
      have := (col1 a).isLt; have := (col1 (a + 12 * t')).isLt; omega)
    have hk2 : ck (a / 12 + t') = ck (a / 12 + 2 * t') := Fin.ext (by
      have := (col1 (a + 12 * t')).isLt; have := (col1 (a + 2 * (12 * t'))).isLt; omega)
    have hdiv : 12 ^ k ∣ t' := hck (a / 12) t' hk1 hk2
    rcases hdiv with ⟨q, rfl⟩
    refine ⟨q, ?_⟩
    rw [pow_succ]
    ring

end OMA.Proof_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H2_R2_H1_R2_H2_R1.H2 := OMA.Proof_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2.main_proof
