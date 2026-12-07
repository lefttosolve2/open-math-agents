import OMAStatements.S_arxiv_2106_11568
import Mathlib

open OMA.S_arxiv_2106_11568

namespace OMA.P_arxiv_2106_11568

variable {R : Type} [CommRing R] (X : ℕ → R)


lemma h_insert (x : ℕ) (S : Finset ℕ) (hx : x ∉ S) (k : ℕ) :
    h X k (insert x S) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, X x ^ p.1 * h X p.2 S := by
  unfold h
  rw [Finset.finsuppAntidiag_insert hx, Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    rintro ⟨u, v⟩ -
    rw [Finset.sum_map, Finset.mul_sum, ← Finset.sum_attach (Finset.finsuppAntidiag S v)]
    apply Finset.sum_congr rfl
    rintro ⟨f, hf⟩ -
    show ∏ i ∈ insert x S, X i ^ (Finsupp.update f x u) i = X x ^ u * ∏ i ∈ S, X i ^ f i
    rw [Finset.prod_insert hx, Finsupp.coe_update, Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hx)]
  · intro p hp q hq hpq
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    rw [Finset.mem_map] at hf1 hf2
    obtain ⟨g1, -, e1⟩ := hf1
    obtain ⟨g2, -, e2⟩ := hf2
    have h1 : f x = p.1 := by
      rw [← e1]; show (Finsupp.update g1.val x p.1) x = p.1; simp
    have h2 : f x = q.1 := by
      rw [← e2]; show (Finsupp.update g2.val x q.1) x = q.1; simp
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.1 (Finset.mem_coe.1 hp)
    have hq' := Finset.HasAntidiagonal.mem_antidiagonal.1 (Finset.mem_coe.1 hq)
    apply hpq
    ext <;> omega

lemma h_zero (S : Finset ℕ) : h X 0 S = 1 := by
  simp [h]

lemma h_empty (k : ℕ) (hk : k ≠ 0) : h X k ∅ = 0 := by
  simp [h, Finset.finsuppAntidiag_empty_of_ne_zero hk]

lemma h_rec (x : ℕ) (S : Finset ℕ) (hx : x ∉ S) (k : ℕ) :
    h X (k + 1) (insert x S) = h X (k + 1) S + X x * h X k (insert x S) := by
  rw [h_insert X x S hx (k + 1), h_insert X x S hx k, Finset.Nat.sum_antidiagonal_succ, Finset.mul_sum]
  simp only [pow_zero, one_mul, pow_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  ring

/-- integer-indexed versions, zero for negative index -/
def U (n m : ℕ) (k : ℤ) : R := if k < 0 then 0 else h X k.toNat (Finset.Icc m n)
def L (m : ℕ) (k : ℤ) : R := if k < 0 then 0 else h X k.toNat (Finset.Icc 1 m)

lemma Icc_insert_left (m n : ℕ) (hm : m ≤ n) : insert m (Finset.Icc (m + 1) n) = Finset.Icc m n := by
  ext i; simp only [Finset.mem_insert, Finset.mem_Icc]; omega

lemma Icc_insert_right (m : ℕ) (hm : 1 ≤ m) : insert m (Finset.Icc 1 (m - 1)) = Finset.Icc 1 m := by
  ext i; simp only [Finset.mem_insert, Finset.mem_Icc]; omega

lemma U_rec (n m : ℕ) (hm : m ≤ n) (k : ℤ) :
    U X n m k = U X n (m + 1) k + X m * U X n m (k - 1) := by
  unfold U
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · rw [if_pos hk, if_pos hk, if_pos (by omega)]; ring
  · simp [h_zero]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = (j : ℤ) + 1 := ⟨k.toNat - 1, by omega⟩
    have e1 : ((j : ℤ) + 1).toNat = j + 1 := by omega
    have e2 : ((j : ℤ) + 1 - 1).toNat = j := by omega
    rw [e1, e2, ← Icc_insert_left m n hm]
    rw [h_rec X m _ (by simp) j]

lemma L_rec (m : ℕ) (hm : 1 ≤ m) (k : ℤ) :
    L X m k = L X (m - 1) k + X m * L X m (k - 1) := by
  unfold L
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · rw [if_pos hk, if_pos hk, if_pos (by omega)]; ring
  · simp [h_zero]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = (j : ℤ) + 1 := ⟨k.toNat - 1, by omega⟩
    have e1 : ((j : ℤ) + 1).toNat = j + 1 := by omega
    have e2 : ((j : ℤ) + 1 - 1).toNat = j := by omega
    rw [e1, e2, ← Icc_insert_right m hm]
    rw [h_rec X m _ (by simp; omega) j]

def F (a n b : ℕ) : R := ∑ l ∈ Finset.range b, U X n (b - l) ((a : ℤ) - l) * L X (b - l) (l : ℤ)

lemma F_step (a n b : ℕ) (hb : 1 ≤ b) (hbn : b + 1 ≤ n) : F X a n (b + 1) = F X a n b := by
  unfold F
  have hL : ∀ l ∈ Finset.range (b + 1), L X (b + 1 - l) (l : ℤ) =
      L X (b - l) (l : ℤ) + X (b + 1 - l) * L X (b + 1 - l) ((l : ℤ) - 1) := by
    intro l hl
    have hl := Finset.mem_range.1 hl
    rw [L_rec X (b + 1 - l) (by omega) (l : ℤ), show b + 1 - l - 1 = b - l by omega]
  rw [Finset.sum_congr rfl (fun l hl => by rw [hL l hl]), Finset.sum_congr rfl (fun l _ => mul_add _ _ _),
    Finset.sum_add_distrib]
  rw [Finset.sum_range_succ (fun l => U X n (b + 1 - l) ((a : ℤ) - l) * L X (b - l) (l : ℤ))]
  rw [Finset.sum_range_succ']
  have z1 : L X (b - b) (b : ℤ) = 0 := by
    simp only [L, Nat.sub_self]
    rw [if_neg (by omega)]
    have : (b : ℤ).toNat = b := by omega
    rw [this]
    exact h_empty X b (by omega)
  have z2 : L X (b + 1 - 0) (((0 : ℕ) : ℤ) - 1) = 0 := by
    simp [L]
  rw [z1, z2, mul_zero, mul_zero, mul_zero, add_zero, add_zero, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l hl
  have hl := Finset.mem_range.1 hl
  rw [U_rec X n (b - l) (by omega) ((a : ℤ) - l)]
  rw [show b + 1 - l = b - l + 1 by omega, show b + 1 - (l + 1) = b - l by omega]
  push_cast
  rw [show (a : ℤ) - (l + 1) = (a : ℤ) - l - 1 by ring, show (l : ℤ) + 1 - 1 = l by ring]
  ring

lemma F_one (a n : ℕ) : F X a n 1 = h X a (Finset.Icc 1 n) := by
  simp [F, U, L, h_zero]

end OMA.P_arxiv_2106_11568

open OMA.P_arxiv_2106_11568 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2106_11568.main := by
  intro R _ X a b n hb hbn
  have hF : ∀ b, 1 ≤ b → b ≤ n → F X a n b = h X a (Finset.Icc 1 n) := by
    intro b hb
    induction b, hb using Nat.le_induction with
    | base => intro _; exact F_one X a n
    | succ b hb ih => intro hbn; rw [F_step X a n b hb hbn]; exact ih (by omega)
  rw [← hF b hb hbn]
  unfold F
  apply Finset.sum_congr rfl
  intro l hl
  congr 1
  · unfold U
    split_ifs with h1 h2 h2
    · omega
    · rfl
    · rw [show ((a : ℤ) - l).toNat = a - l by omega]
    · omega
