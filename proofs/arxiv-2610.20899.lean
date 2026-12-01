import OMAStatements.S_arxiv_2610_20899

-- Proof of arxiv-2610.20899: with g = gcd a b, i ≡ j (mod b / g) gives i * a ≡ j * a
-- (mod (b / g) * a), and b ∣ (b / g) * a = b * (a / g).

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_20899.main := by
  intro a b i j _ _ _ _ h
  have hdvd : b ∣ b / Nat.gcd a b * a := by
    refine ⟨a / Nat.gcd a b, ?_⟩
    calc b / Nat.gcd a b * a = b / Nat.gcd a b * (Nat.gcd a b * (a / Nat.gcd a b)) := by
          rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)]
      _ = (b / Nat.gcd a b * Nat.gcd a b) * (a / Nat.gcd a b) := by ring
      _ = b * (a / Nat.gcd a b) := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_right a b)]
  have hm : i * a ≡ j * a [MOD b / Nat.gcd a b * a] := Nat.ModEq.mul_right' a h
  exact hm.of_dvd hdvd
