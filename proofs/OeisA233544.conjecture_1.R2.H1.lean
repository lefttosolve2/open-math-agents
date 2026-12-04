import OMAReductions.R_OeisA233544_conjecture_1_R2

/-!
Step `OeisA233544.conjecture_1.R2.H1`: `0 < a n` for every `1 < n ≤ 256`.

For each `n` of the certified range an explicit index `k ≤ 8` with `2 * k ^ 2 ≤ n` is exhibited such
that `σ 1 (k ^ 2) + (n - k ^ 2).totient` is prime. `σ 1 x` is rewritten to a sum over
`Finset.range` and the totient to a count over `Finset.range`, so each of the 255 values can be
settled by `decide`.
-/

namespace OMA.A233544

open OeisA233544 Finset Nat ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- Witness index for each `n` of the certified finite range. -/
def kw : Nat -> Nat
  | 16 => 2
  | 17 => 2
  | 21 => 2
  | 25 => 2
  | 26 => 2
  | 31 => 3
  | 34 => 4
  | 36 => 2
  | 40 => 2
  | 45 => 2
  | 46 => 2
  | 51 => 2
  | 52 => 2
  | 53 => 4
  | 57 => 2
  | 65 => 2
  | 66 => 2
  | 67 => 2
  | 69 => 3
  | 70 => 3
  | 71 => 2
  | 73 => 4
  | 79 => 2
  | 81 => 2
  | 82 => 2
  | 85 => 2
  | 86 => 2
  | 88 => 2
  | 91 => 3
  | 93 => 3
  | 97 => 2
  | 103 => 2
  | 105 => 2
  | 106 => 3
  | 113 => 3
  | 117 => 4
  | 121 => 2
  | 122 => 4
  | 124 => 3
  | 129 => 2
  | 130 => 2
  | 131 => 3
  | 137 => 5
  | 139 => 2
  | 141 => 3
  | 142 => 4
  | 144 => 5
  | 145 => 6
  | 148 => 3
  | 156 => 2
  | 157 => 2
  | 160 => 3
  | 161 => 2
  | 162 => 3
  | 163 => 3
  | 165 => 2
  | 166 => 2
  | 169 => 4
  | 171 => 2
  | 173 => 2
  | 175 => 5
  | 176 => 3
  | 177 => 2
  | 178 => 5
  | 181 => 3
  | 184 => 4
  | 186 => 2
  | 188 => 3
  | 189 => 2
  | 193 => 3
  | 197 => 2
  | 201 => 8
  | 202 => 2
  | 204 => 3
  | 205 => 2
  | 206 => 2
  | 208 => 2
  | 211 => 2
  | 213 => 4
  | 214 => 3
  | 216 => 6
  | 220 => 2
  | 221 => 4
  | 226 => 2
  | 232 => 2
  | 236 => 3
  | 237 => 2
  | 241 => 2
  | 243 => 4
  | 245 => 6
  | 246 => 5
  | 247 => 3
  | 248 => 2
  | 249 => 4
  | 250 => 4
  | 254 => 2
  | 256 => 2  | _ => 1

theorem sigma_one_eq_range (x : Nat) :
    σ 1 x = ∑ d ∈ Finset.range (x + 1), if d ∣ x then d else 0 := by
  have h1 : σ 1 x = ∑ d ∈ x.divisors, d := ArithmeticFunction.sigma_one_apply x
  have h2 : ∑ d ∈ x.divisors, d =
      ∑ d ∈ Finset.Ico 1 (x + 1), if d ∣ x then d else 0 := by
    rw [Nat.divisors, Finset.sum_filter]
  have h3 : ∑ d ∈ Finset.Ico 1 (x + 1), (if d ∣ x then d else 0) =
      ∑ d ∈ Finset.range (x + 1), if d ∣ x then d else 0 := by
    refine Finset.sum_subset ?_ ?_
    · intro d hd
      exact Finset.mem_range.mpr (Finset.mem_Ico.mp hd).2
    · intro d hd hnd
      have h0 : d = 0 := by
        have hlt : d < x + 1 := Finset.mem_range.mp hd
        rw [Finset.mem_Ico] at hnd
        by_contra hz
        exact hnd ⟨Nat.pos_of_ne_zero hz, hlt⟩
      rw [h0]
      split <;> rfl
  rw [h1, h2, h3]

theorem btot_eq (m : Nat) :
    m.totient = ∑ i ∈ Finset.range m, if m.Coprime i then 1 else 0 := by
  rw [Nat.totient_eq_card_coprime]
  norm_cast
  rw [Finset.sum_boole]
  norm_cast

theorem sum_pos {s : Finset Nat} {f : Nat -> Nat} (k : Nat) (hk : k ∈ s) (hf : 1 ≤ f k) :
    0 < ∑ i ∈ s, f i := by
  have h1 : f k ≤ ∑ i ∈ s, f i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hk
  omega

set_option maxRecDepth 50000 in
theorem wit_step (m : Nat) (h2 : 2 ≤ m) (hb : m ≤ 256) :
      1 ≤ kw m ∧ kw m ≤ m ∧ kw m ≤ 8 ∧ 2 * kw m ^ 2 ≤ m ∧
        Nat.Prime ((∑ d ∈ Finset.range (kw m ^ 2 + 1), if d ∣ kw m ^ 2 then d else 0)
          + ∑ i ∈ Finset.range (m - kw m ^ 2), if (m - kw m ^ 2).Coprime i then 1 else 0) := by
  interval_cases m
  all_goals decide

end OMA.A233544

open Finset Nat OMA.A233544
open scoped ArithmeticFunction.sigma

theorem OMA.solution : OMA.R_OeisA233544_conjecture_1_R2.H1 := by
  intro n hn1 hn2
  obtain ⟨hk1, hkn, hk8, hk, hp⟩ := wit_step n (by omega) (by omega)
  have hs : σ 1 (kw n ^ 2) = ∑ d ∈ Finset.range (kw n ^ 2 + 1),
      if d ∣ kw n ^ 2 then d else 0 := sigma_one_eq_range (kw n ^ 2)
  have hb : (n - kw n ^ 2).totient =
      ∑ i ∈ Finset.range (n - kw n ^ 2),
        if (n - kw n ^ 2).Coprime i then 1 else 0 := btot_eq (n - kw n ^ 2)
  have hprime : Nat.Prime (σ 1 (kw n ^ 2) + (n - kw n ^ 2).totient) := by
    rw [hs, hb]
    exact hp
  have hmem : kw n ∈ (Finset.Icc 1 n).filter (fun j => 2 * j ^ 2 ≤ n) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkn⟩, hk⟩
  have hone : 1 ≤ (if Nat.Prime (σ 1 (kw n ^ 2) + (n - kw n ^ 2).totient) then 1 else 0) := by
    rw [if_pos hprime]
  have hle : 1 ≤ ∑ j ∈ (Finset.Icc 1 n).filter (fun j => 2 * j ^ 2 ≤ n),
      (if Nat.Prime (σ 1 (j ^ 2) + (n - j ^ 2).totient) then 1 else 0) :=
    sum_pos (kw n) hmem hone
  have hsum : OeisA233544.a n = ∑ j ∈ (Finset.Icc 1 n).filter (fun j => 2 * j ^ 2 ≤ n),
      (if Nat.Prime (σ 1 (j ^ 2) + (n - j ^ 2).totient) then 1 else 0) := rfl
  rw [hsum]
  exact hle
