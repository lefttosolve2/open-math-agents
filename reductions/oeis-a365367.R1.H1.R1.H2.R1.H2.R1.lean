import OMAReductions.R_oeis_a365367_R1_H1_R1_H2_R1

/-!
In the class 8 modulo 81, the previous sieve leaves 16 classes modulo 6561.
Each has 27 lifts modulo 177147. Of these 432 lifts, 144 stop on step nine,
96 on step ten, and 64 on step eleven. The two hypotheses below cover the
128 remaining lifts, in increasing order of the least representative.
-/

namespace OMA.R_oeis_a365367_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a365367

/-- Lower half of the remaining representatives modulo 177147. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n →
    n % 177147 ∈ ([
      8, 1385, 1871, 2924, 4868, 6569, 7784, 9485,
      11591, 13616, 14507, 16532, 19691, 20339, 22607, 23012,
      23255, 25199, 25928, 26738, 28115, 28439, 29654, 31355,
      33299, 33461, 36134, 36215, 36377, 38321, 39050, 40022,
      41237, 41561, 42938, 44477, 46421, 49337, 50795, 53144,
      53711, 56060, 57518, 60434, 62378, 63917, 65294, 65618,
      66833, 67805, 68534, 70478, 70640, 70721, 73394, 73556,
      75500, 77201, 78416, 78740, 80117, 80927, 81656, 83600] : List ℕ) →
    ∃ k : ℕ, (f^[k] (n : ℚ)).den = 1 ∧ (n : ℚ) < f^[k] (n : ℚ)

/-- Upper half of the remaining representatives modulo 177147. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n →
    n % 177147 ∈ ([
      83843, 84248, 86516, 87164, 90323, 92348, 93239, 95264,
      97370, 99071, 100286, 101987, 103931, 104984, 105470, 106847,
      107900, 108386, 112193, 115109, 117053, 118106, 119969, 121022,
      121427, 124343, 126854, 129527, 129770, 131714, 132443, 134549,
      134630, 136250, 137465, 138437, 139166, 139976, 141110, 141353,
      142649, 142892, 144026, 144836, 145565, 146537, 147752, 149372,
      149453, 151559, 152288, 154232, 154475, 157148, 159659, 162575,
      162980, 164033, 165896, 166949, 168893, 171809, 175616, 176102] : List ℕ) →
    ∃ k : ℕ, (f^[k] (n : ℚ)).den = 1 ∧ (n : ℚ) < f^[k] (n : ℚ)

/-- Translating the input by a multiple of 3^k translates its kth iterate by
the corresponding multiple of 5^k. -/
lemma iterate_translate (k : ℕ) (x : ℚ) (t : ℕ) :
    f^[k] (x + ((3 ^ k * t : ℕ) : ℚ)) = f^[k] x + ((5 ^ k * t : ℕ) : ℚ) := by
  induction k generalizing x t with
  | zero => simp
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    have step : f (x + ((3 ^ (k + 1) * t : ℕ) : ℚ)) =
        f x + ((3 ^ k * (5 * t) : ℕ) : ℚ) := by
      unfold f
      rw [round_add_natCast]
      push_cast
      ring
    rw [step, ih]
    push_cast
    ring

lemma lift_hit (n k : ℕ) (hk : k ≤ 11)
    (hd : (f^[k] ((n % 177147 : ℕ) : ℚ)).den = 1)
    (hlt : ((n % 177147 : ℕ) : ℚ) < f^[k] ((n % 177147 : ℕ) : ℚ)) :
    (f^[k] (n : ℚ)).den = 1 ∧ (n : ℚ) < f^[k] (n : ℚ) := by
  let t := 3 ^ (11 - k) * (n / 177147)
  have hn : n % 177147 + 3 ^ k * t = n := by
    dsimp [t]
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hk]
    exact Nat.mod_add_div n 177147
  have hcast : (n : ℚ) = ((n % 177147 : ℕ) : ℚ) + ((3 ^ k * t : ℕ) : ℚ) := by
    exact_mod_cast hn.symm
  have hshift : ((3 ^ k * t : ℕ) : ℚ) ≤ ((5 ^ k * t : ℕ) : ℚ) := by
    exact_mod_cast Nat.mul_le_mul_right t (Nat.pow_le_pow_left (by decide : 3 ≤ 5) k)
  rw [hcast, iterate_translate, Rat.add_natCast_den]
  exact ⟨hd, add_lt_add_of_lt_of_le hlt hshift⟩

lemma of_tables {old : Finset ℕ} {parents left right : List ℕ}
    (hl : ∀ n : ℕ, 1 ≤ n → n % 177147 ∈ left →
      ∃ k : ℕ, (f^[k] (n : ℚ)).den = 1 ∧ (n : ℚ) < f^[k] (n : ℚ))
    (hr : ∀ n : ℕ, 1 ≤ n → n % 177147 ∈ right →
      ∃ k : ℕ, (f^[k] (n : ℚ)).den = 1 ∧ (n : ℚ) < f^[k] (n : ℚ))
    (parentTable : ∀ i : Fin 81, (81 * i.val + 8) ∈ old ∨ (81 * i.val + 8) ∈ parents)
    (childTable : ∀ r ∈ parents, ∀ j : Fin 27,
      let x := 6561 * j.val + r
      x ∈ left ∨ x ∈ right ∨ ∃ t : Fin 3,
        (f^[9 + t.val] (x : ℚ)).den = 1 ∧ (x : ℚ) < f^[9 + t.val] (x : ℚ)) :
    ∀ n : ℕ, 1 ≤ n → n % 81 = 8 → n % 6561 ∉ old →
      ∃ k : ℕ, (f^[k] (n : ℚ)).den = 1 ∧ (n : ℚ) < f^[k] (n : ℚ) := by
  intro n hn h8 hnew
  let i : Fin 81 := ⟨n / 81 % 81, Nat.mod_lt _ (by decide)⟩
  have hi : 81 * i.val + 8 = n % 6561 := by dsimp [i]; omega
  have hparent := parentTable i
  rw [hi] at hparent
  let j : Fin 27 := ⟨n / 6561 % 27, Nat.mod_lt _ (by decide)⟩
  have hj : 6561 * j.val + n % 6561 = n % 177147 := by dsimp [j]; omega
  have hchild := childTable (n % 6561) (hparent.resolve_left hnew) j
  dsimp only at hchild
  rw [hj] at hchild
  rcases hchild with h | h | ⟨t, hd, hlt⟩
  · exact hl n hn h
  · exact hr n hn h
  · exact ⟨9 + t.val, lift_hit n _ (by omega) hd hlt⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → OMA.R_oeis_a365367_R1_H1_R1_H2_R1.H2 := by
  intro hl hr
  apply of_tables (parents := [8, 494, 656, 1223, 1385, 1871, 2195, 2924, 3329, 3410, 3572, 4868, 5030, 5111, 5516, 6245]) hl hr
  · decide +kernel
  · decide +kernel

end OMA.R_oeis_a365367_R1_H1_R1_H2_R1_H2_R1
