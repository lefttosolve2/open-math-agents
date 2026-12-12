import OMAReductions.R_oeis_a069748_R1_H2_R1

-- Credit: @Genbox
namespace OMA.R_oeis_a069748_R1_H2_R1_H3_R1

open OMA.S_oeis_a069748

-- Read the first four digits from the units end using palindrome symmetry.
lemma block (n m : ℕ) (hl : (Nat.digits 10 n).length = m + 4)
    (hp : IsPalindrome10 n) :
    ((n % 10000) % 10 * 1000 + (n % 10000) / 10 % 10 * 100 + (n % 10000) / 100 % 10 * 10 + (n % 10000) / 1000 % 10) * 10 ^ m ≤ n ∧ n < (((n % 10000) % 10 * 1000 + (n % 10000) / 10 % 10 * 100 + (n % 10000) / 100 % 10 * 10 + (n % 10000) / 1000 % 10) + 1) * 10 ^ m := by
  have h := Nat.ofDigits_digits 10 n
  have hr := h
  unfold IsPalindrome10 at hp
  rw [← hp] at hr
  have hb : ∀ x ∈ Nat.digits 10 n, x < 10 := fun _ hx => Nat.digits_lt_base (by decide) hx
  generalize Nat.digits 10 n = l at hl h hr hb
  obtain _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩ := l <;>
    simp only [List.length_cons, List.length_nil] at hl
  all_goals try omega
  simp only [List.forall_mem_cons] at hb
  obtain ⟨ha, hb, hc, hd, ht⟩ := hb
  have he : t.length = m := by omega
  have ht' := Nat.ofDigits_lt_base_pow_length (b := 10) (l := t.reverse)
    (by decide) (fun x hx => ht x (List.mem_reverse.mp hx))
  rw [List.length_reverse, he] at ht'
  simp only [Nat.ofDigits_cons] at h
  have hv : ((n % 10000) % 10 * 1000 + (n % 10000) / 10 % 10 * 100 + (n % 10000) / 100 % 10 * 10 + (n % 10000) / 1000 % 10) = a * 1000 + b * 100 + c * 10 + d := by
    omega
  simp only [Nat.ofDigits_reverse_cons, List.length_cons, he, pow_succ] at hr
  rw [hv]
  constructor <;> nlinarith only [hr, ht', Nat.zero_le (Nat.ofDigits 10 t.reverse)]

-- The two strict bounds express overlap of the cubed base interval with
-- the interval forced by the reversed last four digits of the cube.
set_option maxHeartbeats 4000000 in
lemma compatible : ∀ i j k : Fin 10,
    let p := 9 + 10 * i.val + 100 * j.val + 1000 * k.val
    let rev := fun x : ℕ => x % 10 * 1000 + x / 10 % 10 * 100 + x / 100 % 10 * 10 + x / 1000 % 10
    rev p ^ 3 < (rev (p ^ 3 % 10000) + 1) * 100000000 →
    rev (p ^ 3 % 10000) * 100000000 < (rev p + 1) ^ 3 →
    i.val = 9 ∧ 6 ≤ j.val ∧ 6 ≤ k.val := by
  decide +kernel

def H1 : Prop :=
  ∀ k d : ℕ, 10 ^ 6 ≤ k → k % 1000 = 699 → 6000 ≤ k % 10000 →
    (Nat.digits 10 k).length = d + 1 →
    (Nat.digits 10 (k ^ 3)).length = 3 * d + 3 → IsPalindrome10 k → ¬ IsPalindrome10 (k ^ 3)

def H2 : Prop :=
  ∀ k d : ℕ, 10 ^ 6 ≤ k → k % 1000 = 799 → 6000 ≤ k % 10000 →
    (Nat.digits 10 k).length = d + 1 →
    (Nat.digits 10 (k ^ 3)).length = 3 * d + 3 → IsPalindrome10 k → ¬ IsPalindrome10 (k ^ 3)

def H3 : Prop :=
  ∀ k d : ℕ, 10 ^ 6 ≤ k → k % 1000 = 899 → 6000 ≤ k % 10000 →
    (Nat.digits 10 k).length = d + 1 →
    (Nat.digits 10 (k ^ 3)).length = 3 * d + 3 → IsPalindrome10 k → ¬ IsPalindrome10 (k ^ 3)

def H4 : Prop :=
  ∀ k d : ℕ, 10 ^ 6 ≤ k → k % 1000 = 999 → 6000 ≤ k % 10000 →
    (Nat.digits 10 k).length = d + 1 →
    (Nat.digits 10 (k ^ 3)).length = 3 * d + 3 → IsPalindrome10 k → ¬ IsPalindrome10 (k ^ 3)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a069748_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 n d hn h9 hl hc hp hq
  have hd := (Nat.lt_digits_length_iff (b := 10) (k := 6) (by decide) n).mpr hn
  let m := d - 3
  obtain ⟨a,b⟩ := block n m (by unfold m; omega) hp
  obtain ⟨c,e⟩ := block (n ^ 3) (3 * m + 8) (by unfold m; omega) hq
  rw [pow_add, mul_comm 3 m, pow_mul, show (10:ℕ)^8 = 100000000 by decide] at c e
  have u := lt_of_le_of_lt (Nat.pow_le_pow_left a 3) e
  have v := lt_of_le_of_lt c (Nat.pow_lt_pow_left b (by decide : 3 ≠ 0))
  rw [mul_pow, mul_comm ((10 ^ m) ^ 3), ← mul_assoc, Nat.pow_mod] at u v
  have hu := Nat.lt_of_mul_lt_mul_right u
  have hv := Nat.lt_of_mul_lt_mul_right v
  let i : Fin 10 := ⟨n / 10 % 10, by omega⟩
  let j : Fin 10 := ⟨n / 100 % 10, by omega⟩
  let k : Fin 10 := ⟨n / 1000 % 10, by omega⟩
  have he : 9 + 10 * i.val + 100 * j.val + 1000 * k.val = n % 10000 := by
    simp only [i,j,k]
    omega
  have h := compatible i j k
  dsimp only at h
  rw [he] at h
  specialize h hu hv
  simp only [i,j,k] at h
  have hs : 6000 ≤ n % 10000 := by omega
  have cases' : n % 1000 = 699 ∨ n % 1000 = 799 ∨ n % 1000 = 899 ∨ n % 1000 = 999 := by omega
  rcases cases' with f | f | f | f
  · exact h1 n d hn f hs hl hc hp hq
  · exact h2 n d hn f hs hl hc hp hq
  · exact h3 n d hn f hs hl hc hp hq
  · exact h4 n d hn f hs hl hc hp hq

end OMA.R_oeis_a069748_R1_H2_R1_H3_R1