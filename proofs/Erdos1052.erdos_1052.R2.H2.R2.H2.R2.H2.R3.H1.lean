import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R2.H2.R2.H2.R3.H1
-- Credit: @dogaozden

namespace OpusE_C

theorem step_le {x y : ℕ} (hxo : Odd x) (hyo : Odd y) (hd : y ∣ 1 + x) : 2 * y ≤ 1 + x := by
  obtain ⟨m, hm⟩ := hd
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · interval_cases m
    · omega
    · obtain ⟨i, hi⟩ := hxo; obtain ⟨j, hj⟩ := hyo; omega
  · nlinarith

theorem chain_le {S : Finset ℕ} (hSo : ∀ s ∈ S, Odd s) {r : ℕ → ℕ → Prop}
    (hr : ∀ x y, r x y → y ∈ S ∧ y ∣ 1 + x) {t q : ℕ} (ht : t ∈ S)
    (hq : Relation.ReflTransGen r t q) : q ∈ S ∧ q ≤ t := by
  induction hq with
  | refl => exact ⟨ht, le_refl _⟩
  | @tail b d _ hbd ih =>
    obtain ⟨hbS, hbt⟩ := ih
    obtain ⟨hdS, hdb⟩ := hr b d hbd
    have := step_le (hSo b hbS) (hSo d hdS) hdb
    exact ⟨hdS, by omega⟩

theorem two_edges {f z h : ℕ} (hfo : Odd f) (hz : z.Prime) (hh : h.Prime) (hz3 : 3 ≤ z) (hh3 : 3 ≤ h)
    (hzh : z ≠ h) (hzd : z ∣ 1 + f) (hhd : h ∣ 1 + f) : 2 * z * h ≤ 1 + f := by
  have hcop : Nat.Coprime z h := (Nat.coprime_primes hz hh).mpr hzh
  have hzh' : z * h ∣ 1 + f := hcop.mul_dvd_of_dvd_of_dvd hzd hhd
  have h2 : 2 ∣ 1 + f := by obtain ⟨k, hk⟩ := hfo; exact ⟨k + 1, by omega⟩
  have hc2 : Nat.Coprime 2 (z * h) :=
    Nat.Coprime.mul_right ((Nat.coprime_primes Nat.prime_two hz).mpr (by omega))
      ((Nat.coprime_primes Nat.prime_two hh).mpr (by omega))
  have := hc2.mul_dvd_of_dvd_of_dvd h2 hzh'
  rw [← mul_assoc] at this
  exact Nat.le_of_dvd (by omega) this

end OpusE_C

open OpusE_C in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R3.H1 := by
  intro c0 hc _ a S
  dsimp only
  intro ha _ hSu hS t ht hta f h q hqS' htf hfh hz hhq
  have hS3 : ∀ s ∈ S, 3 ≤ s := fun s hs => (Finset.mem_Icc.mp (hSu hs)).1
  have hSo : ∀ s ∈ S, Odd s := fun s hs => (hS s hs).1.odd_of_ne_two (by have := hS3 s hs; omega)
  obtain ⟨hfS, hft⟩ := chain_le hSo (fun x y hxy => hxy.1) ht htf
  obtain ⟨⟨hhS, hhf⟩, hhmax⟩ := hfh
  obtain ⟨hqS, hqh⟩ := chain_le hSo (fun x y hxy => hxy.1) hhS hhq
  obtain ⟨z, ⟨hzS, hzf⟩, hzh⟩ := hz
  have h6 := two_edges (hSo f hfS) (hS z hzS).1 (hS h hhS).1 (hS3 z hzS) (hS3 h hhS) hzh hzf hhf
  have hz3 := hS3 z hzS
  have hzleh : z ≤ h := hhmax z ⟨hzS, hzf⟩
  have hzlt : z < h := lt_of_le_of_ne hzleh hzh
  have hho : Odd h := hSo h hhS
  have hzo : Odd z := hSo z hzS
  have ht2 : t ≤ 2 ^ a + 1 := Nat.le_of_dvd (by positivity) hta
  have h6' : 6 * h ≤ 1 + f := by nlinarith
  have h5 : 5 ≤ h := by
    obtain ⟨i, hi⟩ := hho; obtain ⟨j, hj⟩ := hzo; omega
  refine ⟨h5, hqh, by omega, by omega, by omega⟩
