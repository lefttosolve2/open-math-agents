import OMAReductions.R_oeis_a261312_R1
import Mathlib

/-!
# Density of the integers avoiding finitely many prime-Fibonacci indices

The indices `k` with `fib k` prime are pairwise coprime: a common divisor `d ≥ 3` of two of
them gives `fib d ∣ fib k` with `fib d ≥ 2`, forcing `d = k`; and an even such index is `4`.

For a finite set `s` of pairwise coprime positive integers let `cnt s N` be the number of
`n ∈ [1, N]` divisible by no element of `s`.  If `k` is coprime to all elements of `s`, then
`n = k m` avoids `s` iff `m` does, so `cnt (insert k s) N = cnt s N - cnt s (N / k)`.
By induction on `s`, `cnt s N / N → ∏ (1 - 1 / k)`.
-/

namespace OMA.A261312Density

open Finset Filter Topology

/-- The number of `n ∈ [1, N]` divisible by no element of `s`. -/
def cnt (s : Finset ℕ) (N : ℕ) : ℕ := ((Icc 1 N).filter (fun n => ∀ k ∈ s, ¬ k ∣ n)).card

theorem three_le {k : ℕ} (h : (Nat.fib k).Prime) : 3 ≤ k := by
  by_contra hk
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases this with rfl | rfl | rfl <;> norm_num [Nat.fib_add_two] at h

theorem eq_of_dvd {k d : ℕ} (h : (Nat.fib k).Prime) (hd : d ∣ k) (hle : 3 ≤ d) : d = k := by
  have hk := three_le h
  have h2 : Nat.fib 3 ≤ Nat.fib d := Nat.fib_mono hle
  have h3 : Nat.fib 3 = 2 := by decide
  rcases h.eq_one_or_self_of_dvd _ (Nat.fib_dvd d k hd) with h' | h'
  · omega
  · obtain ⟨a, rfl⟩ : ∃ a, d = a + 2 := ⟨d - 2, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, k = b + 2 := ⟨k - 2, by omega⟩
    have := Nat.fib_add_two_strictMono.injective h'
    omega

theorem eq_four_of_even {k : ℕ} (h : (Nat.fib k).Prime) (h2 : 2 ∣ k) : k = 4 := by
  have hk := three_le h
  obtain ⟨m, rfl⟩ := h2
  by_contra hne
  have := eq_of_dvd h (Dvd.intro_left 2 rfl) (show 3 ≤ m by omega)
  omega

theorem fib_coprime {k l : ℕ} (hk : (Nat.fib k).Prime) (hl : (Nat.fib l).Prime) (hne : k ≠ l) :
    Nat.Coprime k l := by
  have hk3 := three_le hk
  have hl3 := three_le hl
  have hg0 : Nat.gcd k l ≠ 0 := by
    intro h0
    have := Nat.eq_zero_of_gcd_eq_zero_left h0
    omega
  rcases (show Nat.gcd k l = 1 ∨ Nat.gcd k l = 2 ∨ 3 ≤ Nat.gcd k l by omega) with h | h | h
  · exact h
  · have h1 := eq_four_of_even hk (h ▸ Nat.gcd_dvd_left k l)
    have h2 := eq_four_of_even hl (h ▸ Nat.gcd_dvd_right k l)
    omega
  · have h1 := eq_of_dvd hk (Nat.gcd_dvd_left k l) h
    have h2 := eq_of_dvd hl (Nat.gcd_dvd_right k l) h
    omega

theorem step_count (s : Finset ℕ) (k N : ℕ) (hk : 0 < k) (hcop : ∀ j ∈ s, Nat.Coprime j k) :
    ((Icc 1 N).filter (fun n => (∀ j ∈ s, ¬ j ∣ n) ∧ k ∣ n)).card = cnt s (N / k) := by
  unfold cnt
  symm
  apply Finset.card_bij (fun i _ => i * k)
  · intro i hi
    simp only [mem_filter, mem_Icc] at hi ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hi
    exact ⟨⟨Nat.mul_pos h1 hk, (Nat.le_div_iff_mul_le hk).mp h2⟩,
      fun j hj hd => h3 j hj ((hcop j hj).dvd_of_dvd_mul_right hd), dvd_mul_left _ _⟩
  · intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_right hk h
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn
    obtain ⟨⟨h1, h2⟩, h3, ⟨m, rfl⟩⟩ := hn
    refine ⟨m, ?_, by ring⟩
    simp only [mem_filter, mem_Icc]
    refine ⟨⟨?_, (Nat.le_div_iff_mul_le hk).mpr (by rw [mul_comm]; exact h2)⟩,
      fun j hj hd => h3 j hj (Dvd.dvd.mul_left hd k)⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp at h1
    · exact hm

theorem count_insert (s : Finset ℕ) (k N : ℕ) (hk : 0 < k) (hcop : ∀ j ∈ s, Nat.Coprime j k) :
    cnt (insert k s) N + cnt s (N / k) = cnt s N := by
  rw [← step_count s k N hk hcop]
  unfold cnt
  rw [← Finset.card_filter_add_card_filter_not
    (s := (Icc 1 N).filter (fun n => ∀ j ∈ s, ¬ j ∣ n)) (fun n => k ∣ n),
    Finset.filter_filter, Finset.filter_filter, add_comm]
  congr 1
  refine congrArg _ ?_
  ext n
  simp only [Finset.mem_filter, Finset.forall_mem_insert]
  tauto

theorem tendsto_div_div (k : ℕ) (hk : 0 < k) :
    Tendsto (fun N : ℕ => ((N / k : ℕ) : ℝ) / N) atTop (𝓝 (1 / (k : ℝ))) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hlow : Tendsto (fun N : ℕ => 1 / (k : ℝ) - 1 / (N : ℝ)) atTop (𝓝 (1 / (k : ℝ))) := by
    have := (tendsto_const_nhds (x := 1 / (k : ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hq : (N : ℝ) < k * (((N / k : ℕ) : ℝ) + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ N hk
    have h1 : (N : ℝ) / k < ((N / k : ℕ) : ℝ) + 1 := by rw [div_lt_iff₀' hk']; exact hq
    have e : (1 / (k : ℝ) - 1 / N) * N = N / k - 1 := by field_simp
    rw [le_div_iff₀ hN', e]
    linarith
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [div_le_iff₀ hN']
    have : ((N / k : ℕ) : ℝ) ≤ (N : ℝ) / k := Nat.cast_div_le
    calc ((N / k : ℕ) : ℝ) ≤ (N : ℝ) / k := this
      _ = 1 / (k : ℝ) * N := by ring

theorem dens (s : Finset ℕ) (h1 : ∀ k ∈ s, 0 < k)
    (hc : ∀ k ∈ s, ∀ l ∈ s, k ≠ l → Nat.Coprime k l) :
    Tendsto (fun N : ℕ => (cnt s N : ℝ) / (N : ℝ)) atTop (𝓝 (∏ k ∈ s, (1 - 1 / (k : ℝ)))) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    simp [cnt, hN']
  | insert k s hks ih =>
    have hk : 0 < k := h1 k (Finset.mem_insert_self k s)
    have hcop : ∀ j ∈ s, Nat.Coprime j k := fun j hj =>
      hc j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_self k s)
        (fun h => hks (h ▸ hj))
    have ih' := ih (fun j hj => h1 j (Finset.mem_insert_of_mem hj))
      (fun a ha b hb => hc a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb))
    have hdiv : Tendsto (fun N : ℕ => N / k) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b =>
        ⟨b * k, fun n hn => (Nat.le_div_iff_mul_le hk).mpr hn⟩
    have h2 := (ih'.comp hdiv).mul (tendsto_div_div k hk)
    have h3 := ih'.sub h2
    rw [Finset.prod_insert hks]
    have e : (∏ k ∈ s, (1 - 1 / (k : ℝ))) - (∏ k ∈ s, (1 - 1 / (k : ℝ))) * (1 / (k : ℝ))
        = (1 - 1 / (k : ℝ)) * ∏ k ∈ s, (1 - 1 / (k : ℝ)) := by ring
    rw [e] at h3
    refine h3.congr fun N => ?_
    have hci := count_insert s k N hk hcop
    have hci' : (cnt (insert k s) N : ℝ) = cnt s N - cnt s (N / k) := by
      have : ((cnt (insert k s) N + cnt s (N / k) : ℕ) : ℝ) = cnt s N := by rw [hci]
      push_cast at this
      linarith
    simp only [Function.comp_apply]
    rw [hci']
    by_cases hM : N / k = 0
    · rw [hM]
      simp [cnt]
    · have hM' : ((N / k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hM
      rw [div_mul_div_cancel₀ hM', sub_div]

end OMA.A261312Density

open OMA.A261312Density in
theorem OMA.solution : OMA.R_oeis_a261312_R1.H2 := by
  intro s hs
  exact dens s (fun k hk => by have := three_le (hs k hk); omega)
    (fun k hk l hl hne => fib_coprime (hs k hk) (hs l hl) hne)
