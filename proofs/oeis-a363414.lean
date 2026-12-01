import OMAStatements.S_oeis_a363414
import Mathlib

/-!
# Shorter proof of OEIS A363414 via paired `2p`-divisible imaginary parts
-/

open OMA.S_oeis_a363414 Finset

private def f (k : ℕ) : ℤ√(-1) := ⟨1, 2 * (k + 1)⟩

private lemma prod_eq (n : ℕ) : prod n = ((∏ k ∈ range n, f k).re, (∏ k ∈ range n, f k).im) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prod, ih, prod_range_succ]
    ext <;> simp [f] <;> ring

private lemma im_dvd {s : Finset ℕ} (h : ℕ → ℤ√(-1)) (m : ℤ) (hh : ∀ k ∈ s, m ∣ (h k).im) :
    m ∣ (∏ k ∈ s, h k).im :=
  prod_induction h (fun z => m ∣ z.im)
    (fun _ _ hz hw => by rw [Zsqrtd.im_mul]; exact dvd_add (dvd_mul_of_dvd_right hw _) (dvd_mul_of_dvd_left hz _))
    (by simp) hh

theorem OMA.solution : type_of% @OMA.S_oeis_a363414.main := by
  intro p hp
  rcases hp.eq_two_or_odd' with rfl | ⟨m, rfl⟩
  · exact ⟨3, by decide, by decide⟩
  · have := hp.two_le
    refine ⟨2 * m, by omega, ?_⟩
    have hdvd : 2 * (2 * (m : ℤ) + 1) ∣ (∏ k ∈ range (2 * m), f k).im := by
      rw [show 2 * m = m + m from two_mul m, prod_range_add, ← prod_range_reflect (fun k => f (m + k)), ← prod_mul_distrib]
      refine im_dvd _ _ fun k hk => ⟨1, ?_⟩
      have hlt : k < m := mem_range.mp hk
      simp [f]
      omega
    obtain ⟨c, hc⟩ := hdvd
    unfold a
    rw [prod_eq, hc, mul_assoc, Int.mul_ediv_cancel_left _ (by decide)]
    exact ⟨c, by push_cast; rfl⟩
