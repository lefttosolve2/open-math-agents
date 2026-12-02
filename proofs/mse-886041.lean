import OMAStatements.S_mse_886041
import Mathlib

open OMA.S_mse_886041 Finset

private lemma beta_add_mul (n k m t : ℕ) (hk : 1 ≤ k) (hm : ∀ d, 1 ≤ d → d ≤ k → d ∣ m) :
    beta (n + t * m) k = beta n k := by
  have hdvd : ∀ a, beta a k ∣ a := fun a => Nat.findGreatest_spec (P := (· ∣ a)) hk (one_dvd a)
  have h1 : ∀ a, 1 ≤ beta a k := fun a => Nat.le_findGreatest (P := (· ∣ a)) hk (one_dvd a)
  refine le_antisymm ?_ ?_
  · refine Nat.le_findGreatest (P := (· ∣ n)) (Nat.findGreatest_le k) ?_
    exact (Nat.dvd_add_left (dvd_mul_of_dvd_right (hm _ (h1 _) (Nat.findGreatest_le k)) t)).mp (hdvd _)
  · refine Nat.le_findGreatest (P := (· ∣ n + t * m)) (Nat.findGreatest_le k) ?_
    exact (Nat.dvd_add_left (dvd_mul_of_dvd_right (hm _ (h1 _) (Nat.findGreatest_le k)) t)).mpr (hdvd _)

private theorem general (k m : ℕ) (hk : 1 ≤ k) (hm : ∀ d, 1 ≤ d → d ≤ k → d ∣ m) :
    divisorSum k m = (table k m).card := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp [divisorSum, table]
  have htbl : table k m = (Icc 1 (k * m)).filter (fun x => x ≤ beta x k * m) := by
    ext x
    simp only [table, mem_image, mem_product, mem_Icc, mem_filter, Prod.exists]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, j, ⟨⟨hi1, hik⟩, hj1, hjm⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos hi1 hj1, Nat.mul_le_mul hik hjm⟩,
        Nat.mul_le_mul (Nat.le_findGreatest (P := (· ∣ i * j)) hik (dvd_mul_right i j)) hjm⟩
    · rintro ⟨⟨hx1, _⟩, hxb⟩
      have hb1 : 1 ≤ beta x k := Nat.le_findGreatest (P := (· ∣ x)) hk (one_dvd x)
      have hbd : beta x k ∣ x := Nat.findGreatest_spec (P := (· ∣ x)) hk (one_dvd x)
      exact ⟨beta x k, x / beta x k,
        ⟨⟨hb1, Nat.findGreatest_le k⟩, Nat.div_pos (Nat.le_of_dvd hx1 hbd) hb1,
          Nat.div_le_of_le_mul hxb⟩, Nat.mul_div_cancel' hbd⟩
  rw [htbl, show divisorSum k m = ((range m).sigma (fun r => range (beta (r + 1) k))).card by
    simp [divisorSum]]
  refine card_bij (fun (p : Σ _ : ℕ, ℕ) _ => p.1 + 1 + p.2 * m) ?_ ?_ ?_
  · rintro ⟨r, t⟩ hp
    simp only [mem_sigma, mem_range, mem_filter, mem_Icc] at hp ⊢
    rw [beta_add_mul _ _ _ _ hk hm]
    have h1 : (t + 1) * m ≤ beta (r + 1) k * m := Nat.mul_le_mul_right m hp.2
    have h2 : beta (r + 1) k * m ≤ k * m := Nat.mul_le_mul_right m (Nat.findGreatest_le k)
    refine ⟨⟨by omega, ?_⟩, ?_⟩ <;> nlinarith
  · rintro ⟨r1, t1⟩ h1 ⟨r2, t2⟩ h2 heq
    simp only [mem_sigma, mem_range] at h1 h2; simp only at heq
    have hmod := congrArg (· % m) (show r1 + t1 * m = r2 + t2 * m by omega)
    simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1.1, Nat.mod_eq_of_lt h2.1] at hmod
    have ht : t1 = t2 := Nat.eq_of_mul_eq_mul_right hm0 (by omega)
    subst hmod; subst ht; rfl
  · intro x hx
    simp only [mem_filter, mem_Icc] at hx
    set r := (x - 1) % m; set q := (x - 1) / m
    have hxq : x = r + 1 + q * m := by have h := Nat.mod_add_div (x - 1) m; rw [mul_comm] at h; change _ = (x - 1) % m + 1 + (x - 1) / m * m; omega
    have hb : beta (r + 1) k = beta x k := by conv_rhs => rw [hxq, beta_add_mul _ _ _ _ hk hm]
    refine ⟨⟨r, q⟩, ?_, hxq.symm⟩
    simp only [mem_sigma, mem_range]
    exact ⟨Nat.mod_lt _ hm0, hb ▸ Nat.lt_of_mul_lt_mul_right (show q * m < beta x k * m by linarith)⟩

theorem OMA.solution : type_of% @OMA.S_mse_886041.main := fun k hk =>
  ⟨general k _ hk fun _ => Nat.dvd_factorial,
   general k _ hk fun _ h1 h2 => dvd_lcm (f := id) (mem_Icc.mpr ⟨h1, h2⟩)⟩
