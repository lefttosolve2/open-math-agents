import OMAStatements.S_mo_44048

namespace OMA.S_mo_44048

/-- number of words of length `m` over `α` whose `f`-images sum to `v` -/
def cnt {α : Type} [Fintype α] (f : α → ℤ × ℤ) (m : ℕ) (v : ℤ × ℤ) : ℕ :=
  ∑ w : Fin m → α, if ∑ i, f (w i) = v then 1 else 0

lemma cnt_zero {α : Type} [Fintype α] (f : α → ℤ × ℤ) (v : ℤ × ℤ) :
    cnt f 0 v = if v = 0 then 1 else 0 := by
  simp [cnt, eq_comm]

lemma cnt_succ {α : Type} [Fintype α] (f : α → ℤ × ℤ) (m : ℕ) (v : ℤ × ℤ) :
    cnt f (m + 1) v = ∑ a, cnt f m (v - f a) := by
  unfold cnt
  rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => α)).sum_comp]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun w _ => ?_
  simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  congr 1
  apply propext
  constructor <;> intro h <;> [rw [← h]; rw [h]] <;> abel

lemma W_eq (n : ℕ) : W n = cnt step n 0 := by
  unfold W cnt; rw [Finset.card_filter]

abbrev A8 := Fin 2 × Fin 2 × Fin 2

/-- a letter `(x, y, z)` moves by `(x - y, y - z)`: `000`, `111` stay, the other six are the six steps -/
def f8 (a : A8) : ℤ × ℤ := (((a.1 : ℕ) : ℤ) - ((a.2.1 : ℕ) : ℤ), ((a.2.1 : ℕ) : ℤ) - ((a.2.2 : ℕ) : ℤ))

lemma sum8 (g : ℤ × ℤ → ℕ) (v : ℤ × ℤ) :
    ∑ a : A8, g (v - f8 a) = 2 * g v + ∑ s : Fin 6, g (v - step s) := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_six, f8, step]
  rw [show ((0:ℤ), (0:ℤ)) = (0 : ℤ × ℤ) from rfl, sub_zero]
  ring

lemma partA (n : ℕ) : ∀ v, cnt f8 n v = ∑ j ∈ Finset.range (n + 1), n.choose j * 2 ^ j * cnt step (n - j) v := by
  induction n with
  | zero => intro v; simp [cnt_zero]
  | succ n ih =>
    intro v
    rw [cnt_succ, sum8 (fun u => cnt f8 n u), ih]
    simp_rw [ih]
    rw [Finset.sum_comm]
    have hs : ∀ j ∈ Finset.range (n + 1), ∑ s : Fin 6, n.choose j * 2 ^ j * cnt step (n - j) (v - step s)
        = n.choose j * 2 ^ j * cnt step (n + 1 - j) v := by
      intro j hj
      rw [← Finset.mul_sum, show n + 1 - j = (n - j) + 1 by have := Finset.mem_range.1 hj; omega, cnt_succ]
    rw [Finset.sum_congr rfl hs, Finset.mul_sum, Finset.sum_range_succ' _ (n + 1)]
    simp only [Nat.choose_succ_succ', add_mul, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ (fun j => n.choose (j + 1) * 2 ^ (j + 1) * cnt step (n + 1 - (j + 1)) v)]
    simp only [Nat.choose_succ_self, zero_mul, add_zero, Nat.choose_zero_right, pow_zero, one_mul,
      Nat.sub_zero]
    rw [Finset.sum_range_succ (fun j => n.choose j * 2 ^ j * cnt step (n + 1 - j) v)]
    have key : ∑ x ∈ Finset.range (n + 1), n.choose x * 2 ^ x * cnt step (n + 1 - x) v
        = ∑ x ∈ Finset.range n, n.choose (x + 1) * 2 ^ (x + 1) * cnt step (n - x) v + cnt step (n + 1) v := by
      rw [Finset.sum_range_succ']
      simp only [Nat.add_sub_add_right, Nat.choose_zero_right, pow_zero, Nat.sub_zero, one_mul]
    have key2 : ∑ i ∈ Finset.range (n + 1), 2 * (n.choose i * 2 ^ i * cnt step (n - i) v)
        = ∑ x ∈ Finset.range (n + 1), n.choose x * 2 ^ (x + 1) * cnt step (n - x) v :=
      Finset.sum_congr rfl (fun i _ => by ring)
    have key3 : ∀ x ∈ Finset.range (n + 1), n.choose x * 2 ^ (x + 1) * cnt step (n + 1 - (x + 1)) v
        = n.choose x * 2 ^ (x + 1) * cnt step (n - x) v := fun x _ => by rw [Nat.add_sub_add_right]
    have key4 : ∀ x ∈ Finset.range n, n.choose (x + 1) * 2 ^ (x + 1) * cnt step (n + 1 - (x + 1)) v
        = n.choose (x + 1) * 2 ^ (x + 1) * cnt step (n - x) v := fun x _ => by rw [Nat.add_sub_add_right]
    rw [← Finset.sum_range_succ (fun x => n.choose x * 2 ^ x * cnt step (n + 1 - x) v) n, key, key2,
      Finset.sum_congr rfl key3, Finset.sum_congr rfl key4]
    ring

/-- number of 0/1 words of length `n` with `k` ones -/
def c (n k : ℕ) : ℕ := ∑ z : Fin n → Fin 2, if (∑ i, ((z i : ℕ))) = k then 1 else 0

lemma c_eq (n : ℕ) : ∀ k, c n k = n.choose k := by
  induction n with
  | zero => intro k; rcases k with _ | k <;> simp [c]
  | succ n ih =>
    intro k
    unfold c
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Fin 2)).sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_one,
      zero_add]
    rcases k with _ | k
    · have h1 : ∀ z : Fin n → Fin 2, ¬ (1 + ∑ i, ((z i : ℕ)) = 0) := fun z => by omega
      simp only [h1, if_false, Finset.sum_const_zero, add_zero]
      have := ih 0; unfold c at this; rw [this]; simp
    · have h1 : ∀ z : Fin n → Fin 2, (1 + ∑ i, ((z i : ℕ)) = k + 1) ↔ (∑ i, ((z i : ℕ)) = k) := fun z => by omega
      simp only [h1]
      have a1 := ih (k + 1); have a2 := ih k; unfold c at a1 a2; rw [a1, a2, Nat.choose_succ_succ', add_comm]

lemma S_le (n : ℕ) (z : Fin n → Fin 2) : ∑ i, ((z i : ℕ)) ≤ n := by
  calc ∑ i, ((z i : ℕ)) ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ => by have := (z i).isLt; omega
    _ = n := by simp

lemma f8sum (n : ℕ) (x y z : Fin n → Fin 2) :
    (∑ i, f8 (x i, y i, z i) = 0) ↔
      ((∑ i, ((x i : ℕ))) = ∑ i, ((y i : ℕ)) ∧ (∑ i, ((y i : ℕ))) = ∑ i, ((z i : ℕ))) := by
  rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
  simp only [f8, Finset.sum_sub_distrib, Prod.fst_zero, Prod.snd_zero, sub_eq_zero]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, ?_⟩ <;> [exact_mod_cast h1; exact_mod_cast h2; exact_mod_cast h1; exact_mod_cast h2]

lemma ind3 (n a b d : ℕ) (hb : b ≤ n) :
    (if a = b ∧ b = d then 1 else 0) = ∑ k ∈ Finset.range (n + 1),
      (if a = k then 1 else 0) * ((if b = k then 1 else 0) * (if d = k then 1 else 0)) := by
  rw [Finset.sum_eq_single b]
  · by_cases h1 : a = b <;> by_cases h2 : b = d <;> simp [h1, h2, eq_comm]
  · intro k _ hk; simp [Ne.symm hk]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

lemma partB (n : ℕ) : cnt f8 n 0 = ∑ k ∈ Finset.range (n + 1), n.choose k ^ 3 := by
  unfold cnt
  rw [← (Equiv.arrowProdEquivProdArrow _ _ _).symm.sum_comp, Fintype.sum_prod_type]
  simp_rw [← (Equiv.arrowProdEquivProdArrow _ _ _).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.arrowProdEquivProdArrow_symm_apply, f8sum]
  simp_rw [fun (x y z : Fin n → Fin 2) => ind3 n (∑ i, ((x i : ℕ))) (∑ i, ((y i : ℕ))) (∑ i, ((z i : ℕ))) (S_le n y)]
  conv_lhs => arg 2; ext x; arg 2; ext y; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [← c_eq n k, pow_three]
  unfold c
  simp only [Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => arg 2; ext y; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]

theorem main_proof : ∀ n : ℕ,
    ∑ j ∈ Finset.range (n + 1), n.choose j ^ 3 =
      ∑ j ∈ Finset.range (n + 1), n.choose j * 2 ^ j * W (n - j) := by
  intro n
  rw [← partB, partA]
  simp only [W_eq]

end OMA.S_mo_44048

theorem OMA.solution : type_of% @OMA.S_mo_44048.main := OMA.S_mo_44048.main_proof
