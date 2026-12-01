import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4_H2_R1_H2_R1_H2_R2

/-! Reduce the mixed prime bound to a sieve on divisors of residual products. -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4_H2_R1_H2_R1_H2_R2_H1_R1

-- Removing two distinct support primes gives a positive deficit and a divisor pair.
def H1 : Prop :=
  ∀ (S : Finset ℕ) (p r u v : ℕ), p ∈ S → r ∈ S → p ≠ r → 0 < u →
    u * (∏ q ∈ S, (1 + q)) = v * (∏ q ∈ S, q) →
    let T := (S.erase p).erase r
    let U := u * ∏ q ∈ T, (1 + q)
    let V := v * ∏ q ∈ T, q
    ∃ D x y : ℕ, 0 < D ∧ U + D = V ∧ x * y = U * V ∧
      D * p = U + x ∧ D * r = U + y

-- Sieve the divisors of the product of the two residual coefficients.
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ B : ℕ, ∀ a e l : ℕ, 5 ≤ a → l.Prime → Odd l → a = e * l →
      (l ∣ c ∨ l.Coprime (2 ^ e + 1)) →
      ∀ T : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      let U := u * ∏ q ∈ T, (1 + q)
      let V := (2 * b) * ∏ q ∈ T, q
      let D := V - U
      ∀ x : ℕ, 0 < D → x ∣ U * V → 0 < x →
      let p := (U + x) / D
      let r := (U + U * V / x) / D
      D ∣ U + x → D ∣ U + U * V / x →
      let S := insert p (insert r T)
      4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      p ∉ T → r ∉ T → p ∣ 2 ^ e + 1 →
      r ∣ (2 ^ a + 1) / (2 ^ e + 1) → ¬ r ∣ 2 ^ e + 1 →
      min S.card (min p r) ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4_H2_R1_H2_R1_H2_R2.H1 := by
  intro pair sieve c hc hf
  obtain ⟨B, bound⟩ := sieve c hc hf
  refine ⟨B, ?_⟩
  intro a S b u ha hn hs hp heq e l hl ho hel hram p hps r hrs hpd hrd hrn
  have hne : p ≠ r := fun h => hrn (h ▸ hpd)
  let T := (S.erase p).erase r
  let U := u * ∏ q ∈ T, (1 + q)
  let V := (2 * b) * ∏ q ∈ T, q
  have hu : 0 < u := Finset.prod_pos fun q _ => by omega
  obtain ⟨D, x, y, hD, hV, hxy, hpx, hry⟩ :=
    pair S p r u (2 * b) hps hrs hne hu heq
  change U + D = V at hV
  change x * y = U * V at hxy
  change D * p = U + x at hpx
  change D * r = U + y at hry
  have hU : 0 < U := Nat.mul_pos hu (Finset.prod_pos fun q _ => by omega)
  have hpos : 0 < U * V := Nat.mul_pos hU (by omega)
  have hx : 0 < x := by by_contra! h; simp [show x = 0 by omega] at hxy; omega
  have hS : insert p (insert r T) = S := by
    unfold T
    rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hne.symm, hrs⟩), Finset.insert_erase hps]
  have hd : V - U = D := by omega
  have hy : U * V / x = y := by rw [← hxy, Nat.mul_div_cancel_left _ hx]
  have dx : V - U ∣ U + x := by rw [hd, ← hpx]; exact dvd_mul_right _ _
  have dy : V - U ∣ U + U * V / x := by rw [hd, hy, ← hry]; exact dvd_mul_right _ _
  have h := bound a e l ha hl ho hel hram T x (show 0 < V - U by omega) ⟨y, hxy.symm⟩ hx dx dy
  let P := (U + x) / (V - U)
  let R := (U + U * V / x) / (V - U)
  have ep : P = p := by simp only [P, hd, ← hpx, Nat.mul_div_cancel_left _ hD]
  have er : R = r := by simp only [R, hd, hy, ← hry, Nat.mul_div_cancel_left _ hD]
  change 4 ≤ (insert P (insert R T)).card → (insert P (insert R T)) ⊆ Finset.Icc 3 u →
    (∀ q ∈ insert P (insert R T), q.Prime ∧ ¬ q ∣ b) →
    P ∉ T → R ∉ T → P ∣ 2 ^ e + 1 → R ∣ (2 ^ a + 1) / (2 ^ e + 1) →
    ¬ R ∣ 2 ^ e + 1 → min (insert P (insert R T)).card (min P R) ≤ B at h
  rw [ep, er, hS] at h
  exact h hn hs hp (by simp [T]) (by simp [T]) hpd hrd hrn

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4_H2_R1_H2_R1_H2_R2_H1_R1
