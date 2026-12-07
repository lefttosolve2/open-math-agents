import OMAReductions.R_oeis_a300666_R1_H1_R1

namespace QuarticLocal

private theorem lift_square {p : ℕ} [Fact p.Prime] (htwo : (2 : ZMod p) ≠ 0)
    {c n z₀ : ℕ} (h₀ : c + z₀ ^ 2 ≡ n [MOD p]) (hz₀ : (z₀ : ZMod p) ≠ 0)
    (k : ℕ) : ∃ z : ℕ, (c + z ^ 2 ≡ n [MOD p ^ (k + 1)]) ∧ (z : ZMod p) ≠ 0 := by
  induction k with
  | zero => exact ⟨z₀, by simpa using h₀, hz₀⟩
  | succ k ih =>
    obtain ⟨z, hz, hz_ne⟩ := ih
    obtain ⟨d, hd⟩ := Nat.modEq_iff_dvd.mp hz
    let u : ZMod p := (d : ZMod p) / (2 * z)
    have hu : 2 * (z : ZMod p) * u = (d : ZMod p) := by
      change (2 * (z : ZMod p)) * ((d : ZMod p) / (2 * (z : ZMod p))) = _
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ (mul_ne_zero htwo hz_ne)]
    have hm : ((p : ZMod p) ^ (k + 1)) = 0 := by simp [pow_succ]
    have hstep : (p : ℤ) ∣ d - 2 * (z : ℤ) * u.val - (p : ℤ) ^ (k + 1) * (u.val : ℤ) ^ 2 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      push_cast
      rw [ZMod.natCast_zmod_val, hu, hm]
      simp
    refine ⟨z + p ^ (k + 1) * u.val, Nat.modEq_iff_dvd.mpr ?_, ?_⟩
    · obtain ⟨e, he⟩ := hstep
      refine ⟨e, ?_⟩
      push_cast at hd ⊢
      calc
        (n : ℤ) - ((c : ℤ) + (z + (p : ℤ) ^ (k + 1) * u.val) ^ 2) =
            ((n : ℤ) - ((c : ℤ) + (z : ℤ) ^ 2)) -
              (p : ℤ) ^ (k + 1) * (2 * (z : ℤ) * u.val + (p : ℤ) ^ (k + 1) * (u.val : ℤ) ^ 2) := by ring
        _ = (p : ℤ) ^ (k + 1) *
              (d - 2 * (z : ℤ) * u.val - (p : ℤ) ^ (k + 1) * (u.val : ℤ) ^ 2) := by rw [hd]; ring
        _ = (p : ℤ) ^ (k + 1 + 1) * e := by rw [he, pow_succ']; ring
    · push_cast
      simpa [hm] using hz_ne

private theorem odd (n p k : ℕ) (hp : p.Prime) (hodd : p ≠ 2) :
    ∃ a t z w : ℕ, a^4+(2*a*t+3*t^2)^2+z^2+w^2 ≡ n [MOD p^k] := by
  cases k with
  | zero => exact ⟨0, 0, 0, 0, by simp [Nat.ModEq, Nat.mod_one]⟩
  | succ k =>
    let : Fact p.Prime := ⟨hp⟩
    have htwo : (2 : ZMod p) ≠ 0 := by
      intro h
      have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
      exact hodd ((Nat.dvd_prime_two_le Nat.prime_two hp.two_le).mp hd)
    obtain ⟨a, ha⟩ : ∃ a : ℕ, (n : ZMod p) - (a : ZMod p) ^ 4 ≠ 0 := by
      by_cases hn : (n : ZMod p) = 0
      · exact ⟨1, by simp [hn]⟩
      · exact ⟨0, by simpa using hn⟩
    obtain ⟨x, y, hxy, hx⟩ : ∃ x y : ZMod p,
        x ^ 2 + y ^ 2 = (n : ZMod p) - (a : ZMod p) ^ 4 ∧ x ≠ 0 := by
      obtain ⟨x, y, hxy⟩ := ZMod.sq_add_sq p ((n : ZMod p) - (a : ZMod p) ^ 4)
      by_cases hx : x = 0
      · refine ⟨y, x, (add_comm _ _).trans hxy, ?_⟩
        intro hy
        exact ha (by simpa [hx, hy] using hxy.symm)
      · exact ⟨x, y, hxy, hx⟩
    have h₀ : a ^ 4 + y.val ^ 2 + x.val ^ 2 ≡ n [MOD p] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_right_comm, add_assoc, hxy]
      ring
    obtain ⟨z, hz, _⟩ := lift_square htwo h₀ (by simpa using hx) k
    exact ⟨a, 0, z, y.val, by simpa [add_right_comm] using hz⟩


private theorem lift_modEq (a b m : ℕ) (h : a ≡ b [MOD m]) :
    a ≡ b [MOD 2 * m] ∨ a + m ≡ b [MOD 2 * m] := by
  obtain ⟨q, hq⟩ := h.dvd
  by_cases he : q % 2 = 0
  · left
    refine Nat.modEq_iff_dvd.mpr ⟨q / 2, ?_⟩
    push_cast
    have hhalf : q = 2 * (q / 2) := by omega
    linear_combination hq + (m : ℤ) * hhalf
  · right
    refine Nat.modEq_iff_dvd.mpr ⟨q / 2, ?_⟩
    push_cast
    have hhalf : q - 1 = 2 * (q / 2) := by omega
    linear_combination hq + (m : ℤ) * hhalf

private theorem shifted_square (offset d n k : ℕ)
    (h : offset + d^2 ≡ n [MOD 8*d^2]) :
    ∃ x : ℕ, x % 2 = 1 ∧ offset + d^2*x^2 ≡ n [MOD 8*d^2*2^k] := by
  induction k with
  | zero => exact ⟨1, rfl, by simpa using h⟩
  | succ k ih =>
    obtain ⟨x, hx, hmod⟩ := ih
    have hnext : 8*d^2*2^(k+1) = 2*(8*d^2*2^k) := by rw [pow_succ]; ring
    rw [hnext]
    rcases lift_modEq _ _ _ hmod with he | ho
    · exact ⟨x, hx, he⟩
    · have hpow (j : ℕ) : (2^(j+1) : ℕ) % 2 = 0 := by
        rw [pow_succ, Nat.mul_mod]
        simp
      have hy : x + 2^(k+1) ≡ 1 [MOD 2] := by
        show (x + 2^(k+1)) % 2 = 1 % 2
        rw [Nat.add_mod, hx, hpow]
      refine ⟨x + 2^(k+2), ?_, ?_⟩
      · rw [Nat.add_mod, hx, hpow (k+1)]
      · have hchange : offset + d^2*(x + 2^(k+2))^2 =
            offset + d^2*x^2 + (8*d^2*2^k)*(x + 2^(k+1)) := by
          rw [show k + 2 = (k + 1) + 1 by omega]
          rw [pow_succ (2 : ℕ) (k+1), pow_succ (2 : ℕ) k]
          ring
        rw [hchange]
        have hadd := (hy.mul_left' (8*d^2*2^k)).add_left (offset + d^2*x^2)
        rw [mul_one, mul_comm (8*d^2*2^k) 2] at hadd
        exact hadd.trans ho

private theorem dyadic (n k : ℕ) (hn : ¬16∣n) :
    ∃ a t z w : ℕ, a^4+(2*a*t+3*t^2)^2+z^2+w^2 ≡ n [MOD 2^k] := by
  have useTemplate (a t z d : ℕ)
      (h : a^4+(2*a*t+3*t^2)^2+z^2+d^2 ≡ n [MOD 8*d^2]) :
      ∃ a t z w : ℕ, a^4+(2*a*t+3*t^2)^2+z^2+w^2 ≡ n [MOD 2^k] := by
    obtain ⟨x, _, hx⟩ := shifted_square _ _ _ k h
    refine ⟨a, t, z, d*x, ?_⟩
    rw [mul_pow]
    exact hx.of_dvd (dvd_mul_left _ _)
  by_cases h8 : n % 8 = 0
  · have h16 : n % 16 ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using hn
    have h32 : n % 32 = 8 ∨ n % 32 = 24 := by omega
    rcases h32 with h | h
    · exact useTemplate 0 0 2 2 (by change 8 = n % 32; exact h.symm)
    · exact useTemplate 0 2 2 2 (by change 24 = n % 32; exact h.symm)
  · have hcases : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 4 ∨
        n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 := by omega
    rcases hcases with h | h | h | h | h | h | h
    · exact useTemplate 0 0 0 1 (by change 1 = n % 8; exact h.symm)
    · exact useTemplate 0 0 1 1 (by change 2 = n % 8; exact h.symm)
    · exact useTemplate 0 1 1 1 (by change 3 = n % 8; exact h.symm)
    · exact useTemplate 1 1 1 1 (by change 4 = n % 8; exact h.symm)
    · exact useTemplate 0 0 2 1 (by change 5 = n % 8; exact h.symm)
    · exact useTemplate 0 1 2 1 (by change 6 = n % 8; exact h.symm)
    · exact useTemplate 1 1 2 1 (by change 7 = n % 8; exact h.symm)


private theorem form_congr {M a t z w b u v x : ℕ} (ha : a ≡ b [MOD M])
    (ht : t ≡ u [MOD M]) (hz : z ≡ v [MOD M]) (hw : w ≡ x [MOD M]) :
    a^4+(2*a*t+3*t^2)^2+z^2+w^2 ≡ b^4+(2*b*u+3*u^2)^2+v^2+x^2 [MOD M] :=
  (((ha.pow 4).add (((((ha.mul_left 2).mul ht).add ((ht.pow 2).mul_left 3))).pow 2)).add (hz.pow 2)).add (hw.pow 2)

private theorem all_moduli (n : ℕ) (hpp : ∀ p k : ℕ, p.Prime → ∃ a t z w : ℕ,
    a^4+(2*a*t+3*t^2)^2+z^2+w^2 ≡ n [MOD p^k]) (M : ℕ) :
    0<M → ∃ a t z w : ℕ, a^4+(2*a*t+3*t^2)^2+z^2+w^2 ≡ n [MOD M] := by
  induction M using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p k hp => exact fun _ => hpp p k hp
  | coprime i j hi hj hc ih jh =>
    intro _
    obtain ⟨a,t,z,w,h⟩ := ih (by omega)
    obtain ⟨b,u,v,x,h'⟩ := jh (by omega)
    let A := Nat.chineseRemainder hc a b
    let T := Nat.chineseRemainder hc t u
    let Z := Nat.chineseRemainder hc z v
    let W := Nat.chineseRemainder hc w x
    exact ⟨A,T,Z,W,(Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨(form_congr A.2.1 T.2.1 Z.2.1 W.2.1).trans h,(form_congr A.2.2 T.2.2 Z.2.2 W.2.2).trans h'⟩⟩

end QuarticLocal

open QuarticLocal in
theorem OMA.solution : OMA.R_oeis_a300666_R1_H1_R1.H1 := by
  intro n hn M hM
  apply all_moduli n _ M hM
  intro p k hp
  by_cases h : p = 2
  · subst p; exact dyadic n k hn
  · exact odd n p k hp h
