import OMAReductions.R_UntouchableNumber_unique_odd_untouchable_conjecture_R1_H2_R1
import Mathlib

-- Credit: @billylubanski

/-
# A rough-complement sieve for the 2 mod 4 Goldbach step

Retain primes n-a for which 13 ≤ a < n/2 and the least prime factor of a
exceeds n^(2/5). Each composite survivor is a product u*v of two primes.
It suffices to put the sifted count and a bilinear prime count on opposite
sides of n/(floor(log₂ n))² times the odd-prime singular correction
∏_{p|n, p>2} (p-1)/(p-2). Both estimates below are conjectural.
-/

namespace OMA.R_UntouchableNumber_unique_odd_untouchable_conjecture_R1_H2_R1_H2_R1

/-- A lower estimate for primes with a rough complement. -/
def H1 : Prop :=
  ∀ n : ℕ, 4096 ≤ n → n % 4 = 2 →
    ¬ (n-3).Prime → ¬ (n-5).Prime → ¬ (n-7).Prime → ¬ (n-11).Prime →
    let F := n.primeFactors.erase 2
    let S := (Finset.Ico 13 (n/2)).filter fun a =>
      (n-a).Prime ∧ n^2 < a.minFac^5
    n * (∏ p ∈ F, p-1) ≤ S.card * (Nat.log 2 n)^2 * (∏ p ∈ F, p-2)

/-- An upper estimate for the number of ordered-by-size factor pairs. -/
def H2 : Prop :=
  ∀ n : ℕ, 4096 ≤ n → n % 4 = 2 →
    ¬ (n-3).Prime → ¬ (n-5).Prime → ¬ (n-7).Prime → ¬ (n-11).Prime →
    let F := n.primeFactors.erase 2
    let B := ((Finset.range n) ×ˢ (Finset.range n)).filter fun uv =>
      uv.1.Prime ∧ uv.2.Prime ∧ uv.1 ≤ uv.2 ∧ n^2 < uv.1^5 ∧
      2 * (uv.1*uv.2) < n ∧ (n-uv.1*uv.2).Prime
    B.card * (Nat.log 2 n)^2 * (∏ p ∈ F, p-2) < n * (∏ p ∈ F, p-1)

lemma factorial_test {x : ℕ} (h : 1 < x ∧ x < 4096 ∧
    x.gcd (if x < 8 then 2 else if x < 64 then 5040 else Nat.factorial 63) = 1) :
    x.Prime := by
  obtain ⟨hx,hl,hg⟩ := h
  by_contra np
  have hm := Nat.minFac_sq_le_self (by omega : 0 < x) np
  have hm2 := (Nat.minFac_prime (show x ≠ 1 by omega)).two_le
  have hdiv : x.minFac ∣ (if x < 8 then 2 else if x < 64 then 5040 else Nat.factorial 63) := by
    split
    · have h2 : x.minFac ≤ 2 := by nlinarith
      rw [show x.minFac = 2 by omega]
    split
    · have h7 : x.minFac ≤ 7 := by nlinarith
      rw [show (5040 : ℕ) = Nat.factorial 7 by decide]
      exact Nat.dvd_factorial (by omega) h7
    exact Nat.dvd_factorial (by omega) (by nlinarith)
  have hd := Nat.dvd_gcd (Nat.minFac_dvd x) hdiv
  rw [hg] at hd
  exact (Nat.minFac_prime (show x ≠ 1 by omega)).not_dvd_one hd

/- The seven-bit field at position t contains a lower prime for 4t+2.
All entries used here are checked by the Lean kernel. -/
set_option maxRecDepth 7000 in
set_option maxHeartbeats 3000000 in
lemma initial (n : ℕ) (hn : 30 ≤ n) (hm : n % 4 = 2) (hi : n < 4096)
    (h3 : ¬ (n-3).Prime) (h5 : ¬ (n-5).Prime)
    (h7 : ¬ (n-7).Prime) (h11 : ¬ (n-11).Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p+q = n := by
  have table : ∀ t : Fin 1024,
      let n := 4*t.val+2
      let p := (0x62c3830a446910a1c197265c58706141850e0c18d3e14b936a2c383264c587060c587061c1830e0c1911a4428d0a14f8b0e0c585060c6930a2c383273c58706142bd161c18b0a0c29726d458706143830e0c8851a1428706346850a0c58706a458706143830e0c2850e0c6930a2c383161c18b0e0c58706141850a0dd850e0c587061c1972234585060c2c30a4469d0aac88d3e14383222c3832234585062c283161c183161c187060c28706141a92e4ce8b0e0c587061419d22348851a1429f0a1c18b0e0c1851a2c28306a52911a942911a2c2833a14f911a4c287060c58706146910a34285262c383061c18b0a0ce972644587061c1850a94587062c3832214f850e0c28b0e0c38322346850a1c187061429f161c191161c1850e0c6930a2c3831a342852614587062c3830a0c187061428306143830e0c18b0e0c6e70a346850af42911a2c283161c19d22348850e0c383061c1b50a4d48b0e0ce9f22346850a1c187062c3830a15e8b0e0c287062c3830a143830a1c18d261438306141852e4c88b0e0c68d0a143830a34285065c587061c18322348852614383065c9a9161c1911a442930a2c3830a1c1911a2c283161c18b0a0c18d7a143832e1528b0e0c585065c287061c1830a1c1870614b93222c383223458506446ab0a1c1851a4c28b0e0c2830614f8b0e0cb8b0e0c383161c1970a34585060c293522c3830a1c18526145870634985161c1853e5c88d16141830a7c88d261458706141850a0c285262c383061c1830e0c2850e0c587061c18b0e0c5870614283062c383161c185060c3830a141831a4c28b0e0c88d2215e850e0c2a93ebcb932e2c3830a0c587060c287061c1832694587067428d22143830e0c2851a4429f0a1c185161c187062c283524469d0a1c1853e143830a1418322348850e0c587062c3830a0c585061428d2e143830e0c287060c6ab0a1c1850a4c28b0e0c383064c98b0e0c185262c3830614f8b0e0c585060c5870634985161c18d1a1428d0a143830e0c1850e0c3832214985161c187061428d16141850e0c18b0e0c58706143830a0c2870644287061c185161c185264458706349850e0c187060c383161c1830a4c287060c28316141910a34285261438306143830e0c285067428706346850a0c18d261458706143830e0c287062c2830a14183161c18b0e0c28316141850e0c1850e0c587061c1831a34285060c2930a1c1830a0c185061438306143830e0c183060c183 : ℕ) >>> (7*t.val) &&& 127
      let check := fun x : ℕ => 1 < x ∧ x < 4096 ∧
        x.gcd (if x < 8 then 2 else if x < 64 then 5040 else Nat.factorial 63) = 1
      30 ≤ n → check p ∧ check (n-p) ∧ p < n-p ∧
        (p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ 13 ≤ p) := by
    decide +kernel
  let t : Fin 1024 := ⟨n/4, by omega⟩
  have h : 4*t.val+2 = n := by dsimp [t]; omega
  have res := table t
  dsimp only at res
  rw [h] at res
  obtain ⟨hp0,hq0,hlt,hcases⟩ := res hn
  have hp := factorial_test hp0
  have hq := factorial_test hq0
  let p := (0x62c3830a446910a1c197265c58706141850e0c18d3e14b936a2c383264c587060c587061c1830e0c1911a4428d0a14f8b0e0c585060c6930a2c383273c58706142bd161c18b0a0c29726d458706143830e0c8851a1428706346850a0c58706a458706143830e0c2850e0c6930a2c383161c18b0e0c58706141850a0dd850e0c587061c1972234585060c2c30a4469d0aac88d3e14383222c3832234585062c283161c183161c187060c28706141a92e4ce8b0e0c587061419d22348851a1429f0a1c18b0e0c1851a2c28306a52911a942911a2c2833a14f911a4c287060c58706146910a34285262c383061c18b0a0ce972644587061c1850a94587062c3832214f850e0c28b0e0c38322346850a1c187061429f161c191161c1850e0c6930a2c3831a342852614587062c3830a0c187061428306143830e0c18b0e0c6e70a346850af42911a2c283161c19d22348850e0c383061c1b50a4d48b0e0ce9f22346850a1c187062c3830a15e8b0e0c287062c3830a143830a1c18d261438306141852e4c88b0e0c68d0a143830a34285065c587061c18322348852614383065c9a9161c1911a442930a2c3830a1c1911a2c283161c18b0a0c18d7a143832e1528b0e0c585065c287061c1830a1c1870614b93222c383223458506446ab0a1c1851a4c28b0e0c2830614f8b0e0cb8b0e0c383161c1970a34585060c293522c3830a1c18526145870634985161c1853e5c88d16141830a7c88d261458706141850a0c285262c383061c1830e0c2850e0c587061c18b0e0c5870614283062c383161c185060c3830a141831a4c28b0e0c88d2215e850e0c2a93ebcb932e2c3830a0c587060c287061c1832694587067428d22143830e0c2851a4429f0a1c185161c187062c283524469d0a1c1853e143830a1418322348850e0c587062c3830a0c585061428d2e143830e0c287060c6ab0a1c1850a4c28b0e0c383064c98b0e0c185262c3830614f8b0e0c585060c5870634985161c18d1a1428d0a143830e0c1850e0c3832214985161c187061428d16141850e0c18b0e0c58706143830a0c2870644287061c185161c185264458706349850e0c187060c383161c1830a4c287060c28316141910a34285261438306143830e0c285067428706346850a0c18d261458706143830e0c287062c2830a14183161c18b0e0c28316141850e0c1850e0c587061c1831a34285060c2930a1c1830a0c185061438306143830e0c183060c183 : ℕ) >>> (7*t.val) &&& 127
  change p < n-p at hlt
  refine ⟨p,n-p,hp,hq,?_,hlt,Nat.add_sub_of_le (by omega : p ≤ n)⟩
  change (n-p).Prime at hq
  change p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ 13 ≤ p at hcases
  rcases hcases with h3'|h5'|h7'|h11'|hle
  · rw [h3'] at hq; contradiction
  · rw [h5'] at hq; contradiction
  · rw [h7'] at hq; contradiction
  · rw [h11'] at hq; contradiction
  · exact hle


lemma semiprime {a n : ℕ} (ha : 13 ≤ a) (han : a < n)
    (hr : n^2 < a.minFac^5) (np : ¬ a.Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u ≤ v ∧ n^2 < u^5 ∧ u*v = a := by
  let u := a.minFac
  let v := a / u
  have pu : u.Prime := Nat.minFac_prime (by omega)
  have uv : u*v = a := Nat.mul_div_cancel' (Nat.minFac_dvd a)
  have ule : u ≤ v := Nat.minFac_le_div (by omega) np
  have hv := pu.two_le.trans ule
  refine ⟨u,v,pu,?_,ule,hr,uv⟩
  by_contra nv
  have hw : u ≤ v.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (show v ≠ 1 by omega)).two_le
      ((Nat.minFac_dvd v).trans (by rw [← uv]; exact dvd_mul_left _ _))
  have hs := (Nat.pow_le_pow_left hw 2).trans (Nat.minFac_sq_le_self (by omega) nv)
  have cube : u^3 ≤ a := by
    rw [pow_succ', ← uv]
    exact Nat.mul_le_mul_left _ hs
  have hh : (u^3)^2 ≤ n^2 := Nat.pow_le_pow_left (cube.trans han.le) _
  rw [← pow_mul] at hh
  exact (Nat.not_lt_of_ge ((Nat.pow_le_pow_right pu.pos (by decide : 5 ≤ 3*2)).trans hh)) hr

theorem main : H1 → H2 →
    OMA.R_UntouchableNumber_unique_odd_untouchable_conjecture_R1_H2_R1.H2 := by
  intro lower upper n hn hm h3 h5 h7 h11
  by_cases hi : n < 4096
  · exact initial n hn hm hi h3 h5 h7 h11
  let S := (Finset.Ico 13 (n/2)).filter fun a =>
    (n-a).Prime ∧ n^2 < a.minFac^5
  let B := ((Finset.range n) ×ˢ (Finset.range n)).filter fun uv =>
    uv.1.Prime ∧ uv.2.Prime ∧ uv.1 ≤ uv.2 ∧ n^2 < uv.1^5 ∧
    2 * (uv.1*uv.2) < n ∧ (n-uv.1*uv.2).Prime
  by_contra no
  have sub : S ⊆ B.image (fun uv => uv.1*uv.2) := by
    intro a ha
    obtain ⟨hi, hp, hrough⟩ := Finset.mem_filter.mp ha
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hi
    have np : ¬ a.Prime := fun ap =>
      no ⟨a,n-a,ap,hp,hlo,by omega,Nat.add_sub_of_le (by omega)⟩
    obtain ⟨u,v,pu,pv,hu,ht,he⟩ := semiprime hlo (by omega : a < n) hrough np
    have hv : v ≤ a := by
      rw [← he]
      exact Nat.le_mul_of_pos_left v pu.pos
    apply Finset.mem_image.mpr
    refine ⟨(u,v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by dsimp; omega), Finset.mem_range.mpr (by dsimp; omega)⟩,
      pu, pv, hu, ht, ?_, ?_⟩, he⟩
    · change 2*(u*v) < n
      omega
    · change (n-u*v).Prime
      rwa [he]
  have card : S.card ≤ B.card := (Finset.card_le_card sub).trans Finset.card_image_le
  have lo := lower n (by omega) hm h3 h5 h7 h11
  have up := upper n (by omega) hm h3 h5 h7 h11
  exact (not_lt_of_ge (lo.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ card)))) up

end OMA.R_UntouchableNumber_unique_odd_untouchable_conjecture_R1_H2_R1_H2_R1
