import OMAReductions.R_oeis_a167495_R1

/-! Step oeis-a167495.R1.H1: every record value `r > 3` of the differences `d n` with
`1 ≤ n ≤ 3000` is a greater twin prime.

A single pass over `n = 1, ..., 3000` carries `a (n + 1)`, the running maximum `mx` of
`d 1, ..., d n` (or `0`), and a flag. At each step the new difference `δ` must satisfy
`δ ≤ mx`, `δ ≤ 3`, or be one of the eight values `5, 13, 31, 61, 139, 283, 571, 1153` (the record
values `> 3` in this range, each a greater twin prime). The kernel evaluates the pass once. A record
`d n` is larger than every earlier difference, hence larger than `mx`, which is `0` or one of
them; so the flag puts it among the eight values. -/

namespace A167495Records

open OMA.S_oeis_a167495

/-- The recurrence step: `a (k + 2) = step k (a (k + 1))`. -/
def step (k x : ℕ) : ℕ :=
  if (k + 2) % 2 = 1 then x + Nat.gcd (k + 2) x else x + Nat.gcd k x

private theorem a_step (k : ℕ) : a (k + 2) = step k (a (k + 1)) := by
  simp only [a, step]

/-- The record values `> 3` of `d` in the range. -/
def good (x : ℕ) : Bool :=
  Nat.beq x 5 || (Nat.beq x 13 || (Nat.beq x 31 || (Nat.beq x 61 || (Nat.beq x 139 ||
    (Nat.beq x 283 || (Nat.beq x 571 || Nat.beq x 1153))))))

private theorem good_prime {x : ℕ} (h : good x = true) : x.Prime ∧ (x - 2).Prime := by
  simp only [good, Bool.or_eq_true] at h
  rcases h with h | h | h | h | h | h | h | h <;>
    (obtain rfl := Nat.eq_of_beq_eq_true h; norm_num)

/-- After `k` steps: `a (k + 1)`, the running maximum of `d 1, ..., d k`, and the flag. -/
noncomputable def st (k : ℕ) : ℕ × ℕ × Bool :=
  Nat.rec (2, 0, true) (fun m s =>
    (step m s.1, max s.2.1 (step m s.1 - s.1),
      s.2.2 && (Nat.ble (step m s.1 - s.1) s.2.1 || (Nat.ble (step m s.1 - s.1) 3 ||
        good (step m s.1 - s.1))))) k

private theorem st_succ (k : ℕ) : st (k + 1) =
    (step k (st k).1, max (st k).2.1 (step k (st k).1 - (st k).1),
      (st k).2.2 && (Nat.ble (step k (st k).1 - (st k).1) (st k).2.1 ||
        (Nat.ble (step k (st k).1 - (st k).1) 3 || good (step k (st k).1 - (st k).1)))) := rfl

/-- The claim at `n`. -/
def P (n : ℕ) : Prop :=
  (∀ m : ℕ, 1 ≤ m → m < n → d m < d n) → 3 < d n → (d n).Prime ∧ (d n - 2).Prime

private theorem st_inv (k : ℕ) : (st k).1 = a (k + 1) ∧
    ((st k).2.1 = 0 ∨ ∃ m, 1 ≤ m ∧ m ≤ k ∧ d m = (st k).2.1) ∧
    ((st k).2.2 = true → ∀ n, 1 ≤ n → n ≤ k → P n) := by
  induction k with
  | zero => exact ⟨rfl, Or.inl rfl, fun _ n h1 h2 => by omega⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hd : d (k + 1) = step k (st k).1 - (st k).1 := by
      rw [h1, ← a_step]; rfl
    rw [st_succ]
    refine ⟨by rw [h1]; exact (a_step k).symm, ?_, ?_⟩
    · dsimp only
      rcases le_total (st k).2.1 (step k (st k).1 - (st k).1) with hle | hle
      · right; exact ⟨k + 1, by omega, le_rfl, by rw [max_eq_right hle, hd]⟩
      · rw [max_eq_left hle]
        rcases h2 with h2 | ⟨m, hm1, hm2, hm3⟩
        · left; exact h2
        · right; exact ⟨m, hm1, by omega, hm3⟩
    · dsimp only
      intro hf n hn1 hn2
      rw [Bool.and_eq_true] at hf
      obtain ⟨hf1, hf2⟩ := hf
      rcases Nat.lt_or_ge n (k + 1) with hlt | hge
      · exact h3 hf1 n hn1 (by omega)
      · obtain rfl : n = k + 1 := by omega
        intro hrec h3d
        simp only [Bool.or_eq_true] at hf2
        rcases hf2 with hf2 | hf2 | hf2
        · have hle := Nat.le_of_ble_eq_true hf2
          rcases h2 with h2 | ⟨m, hm1, hm2, hm3⟩
          · omega
          · have := hrec m hm1 (by omega)
            rw [hm3, hd] at this
            omega
        · have := Nat.le_of_ble_eq_true hf2
          omega
        · rw [hd]
          exact good_prime hf2

private theorem check : (st 3000).2.2 = true := by decide +kernel

end A167495Records

open A167495Records in
theorem OMA.solution : OMA.R_oeis_a167495_R1.H1 := by
  intro n hn1 hn2
  exact (st_inv 3000).2.2 check n hn1 hn2
