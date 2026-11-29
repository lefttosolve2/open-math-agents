import OMAStatements.S_arxiv_2504_01364

/-!
# Disproof of Conjecture 10 of arXiv:2504.01364

We disprove Conjecture 10 of Berikkyzy, Hogenson, Kirsch, and McDonald
(arXiv:2504.01364v1) by taking `ℓ = 2`, `k = max N 6`, `n = 2 * k`, and `t = k + 1`.
For this choice, `i0 (2 * k) 2 = k - 2`, and exact evaluation of the t-star counts yields
`st (k + 1) (G (2 * k) 2 (k - 2)) = k * C(2k - 1, k + 1) + 2` and
`st (k + 1) (G (2 * k) 2 1) = 3 * C(2k - 1, k + 1) + (2k - 4) * C(2k - 2, k + 1)`.
Using `(2k - 1) * C(2k - 2, k + 1) = (k - 2) * C(2k - 1, k + 1)`, we obtain
`(2k - 1) * st (k + 1) (G (2 * k) 2 1) ≤ (2k - 1) * st (k + 1) (G (2 * k) 2 (k - 2))`,
contradicting the claimed strict inequality.
-/

namespace Arxiv250401364Disproof

open OMA.S_arxiv_2504_01364

private lemma deg_inl {a i c : ℕ} (x : Fin a) :
    (Finset.univ.filter ((Gr a i c).Adj (Sum.inl x))).card = a + i + c - 1 := by
  have h : Finset.univ.filter ((Gr a i c).Adj (Sum.inl x)) = Finset.univ.erase (Sum.inl x) := by
    ext u
    simp [Gr, part, ne_comm]
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  omega

private lemma deg_inr_inl {a i c : ℕ} (x : Fin i) :
    (Finset.univ.filter ((Gr a i c).Adj (Sum.inr (Sum.inl x)))).card = a := by
  have h : Finset.univ.filter ((Gr a i c).Adj (Sum.inr (Sum.inl x))) =
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext u
    rcases u with y | y | y <;> simp [Gr, part]
  rw [h, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma deg_inr_inr {a i c : ℕ} (x : Fin c) :
    (Finset.univ.filter ((Gr a i c).Adj (Sum.inr (Sum.inr x)))).card = a + c - 1 := by
  let f : Fin a ↪ Fin a ⊕ Fin i ⊕ Fin c := ⟨Sum.inl, Sum.inl_injective⟩
  let g : Fin c ↪ Fin a ⊕ Fin i ⊕ Fin c :=
    ⟨fun y => Sum.inr (Sum.inr y), fun _ _ h => Sum.inr.inj (Sum.inr.inj h)⟩
  have hf : ∀ y, f y = Sum.inl y := fun _ => rfl
  have hg : ∀ y, g y = Sum.inr (Sum.inr y) := fun _ => rfl
  have h : Finset.univ.filter ((Gr a i c).Adj (Sum.inr (Sum.inr x))) =
      Finset.univ.map f ∪ (Finset.univ.erase x).map g := by
    ext u
    rcases u with y | y | y <;> simp [Gr, part, hf, hg, ne_comm]
  have hdisj : Disjoint (Finset.univ.map f) ((Finset.univ.erase x).map g) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    rcases Finset.mem_map.mp hu1 with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hu2 with ⟨_, _, h2⟩
    cases h2
  rw [h, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin]
  have hc : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 x)
  omega

private lemma st_Gr {a i c t : ℕ} (ht : t ≠ 1) :
    st t (Gr a i c) = a * (a + i + c - 1).choose t + i * a.choose t + c * (a + c - 1).choose t := by
  unfold st
  rw [if_neg ht, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [deg_inl, deg_inr_inl, deg_inr_inr, add_assoc]

private lemma choose_ratio (k : ℕ) (hk : 6 ≤ k) :
    (2 * k - 1) * (2 * k - 2).choose (k + 1) = (k - 2) * (2 * k - 1).choose (k + 1) := by
  have h1 : (2 * k - 2).choose (k + 1) = (2 * k - 2).choose (k - 3) := by
    rw [← Nat.choose_symm (by omega : k + 1 ≤ 2 * k - 2)]
    congr 1; omega
  have h2 : (2 * k - 1).choose (k + 1) = (2 * k - 1).choose (k - 2) := by
    rw [← Nat.choose_symm (by omega : k + 1 ≤ 2 * k - 1)]
    congr 1; omega
  rw [h1, h2]
  have h3 := Nat.add_one_mul_choose_eq (2 * k - 2) (k - 3)
  have hm : 2 * k - 2 + 1 = 2 * k - 1 := by omega
  have hr : k - 3 + 1 = k - 2 := by omega
  rw [hm, hr] at h3
  linarith

private theorem counterexample :
    ¬ (∀ ℓ : ℤ, -1 ≤ ℓ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ℓ ≤ (n : ℤ) - 3 →
      ∀ t : ℕ, 1 ≤ t → t ≤ n - 1 → (2 * t : ℤ) < n + ℓ + 1 →
        st t (G n ℓ (i0 n ℓ)) < st t (G n ℓ 1)) := by
  intro hmain
  obtain ⟨N, hN⟩ := hmain 2 (by omega)
  set k := max N 6
  have hk : 6 ≤ k := le_max_right N 6
  have hlt := hN (2 * k) (by omega) (by omega) (k + 1) (by omega) (by omega) (by omega)
  have hi0 : i0 (2 * k) 2 = k - 2 := by
    unfold i0
    omega
  rw [hi0] at hlt
  have hLHS : st (k + 1) (G (2 * k) 2 (k - 2)) = k * (2 * k - 1).choose (k + 1) + 2 := by
    unfold G
    have ha : (((k - 2 : ℕ) : ℤ) + 2).toNat = k := by omega
    have hc : (((2 * k : ℕ) : ℤ) - 2 * ((k - 2 : ℕ) : ℤ) - 2).toNat = 2 := by omega
    rw [ha, hc, st_Gr (by omega)]
    have hsum1 : k + (k - 2) + 2 - 1 = 2 * k - 1 := by omega
    have hsum2 : k + 2 - 1 = k + 1 := by omega
    rw [hsum1, hsum2, Nat.choose_eq_zero_of_lt (by omega : k < k + 1), Nat.choose_self]
    ring
  have hRHS : st (k + 1) (G (2 * k) 2 1) =
      3 * (2 * k - 1).choose (k + 1) + (2 * k - 4) * (2 * k - 2).choose (k + 1) := by
    unfold G
    have ha : (((1 : ℕ) : ℤ) + 2).toNat = 3 := by omega
    have hc : (((2 * k : ℕ) : ℤ) - 2 * ((1 : ℕ) : ℤ) - 2).toNat = 2 * k - 4 := by omega
    rw [ha, hc, st_Gr (by omega)]
    have hsum1 : 3 + 1 + (2 * k - 4) - 1 = 2 * k - 1 := by omega
    have hsum2 : 3 + (2 * k - 4) - 1 = 2 * k - 2 := by omega
    rw [hsum1, hsum2, Nat.choose_eq_zero_of_lt (by omega : 3 < k + 1)]
    ring
  rw [hLHS, hRHS] at hlt
  have hmul : (2 * k - 1) * (k * (2 * k - 1).choose (k + 1) + 2) <
      (2 * k - 1) * (3 * (2 * k - 1).choose (k + 1) + (2 * k - 4) * (2 * k - 2).choose (k + 1)) :=
    Nat.mul_lt_mul_of_pos_left hlt (by omega)
  have hratio := choose_ratio k hk
  set C := (2 * k - 1).choose (k + 1)
  have hR : (2 * k - 1) * (3 * C + (2 * k - 4) * (2 * k - 2).choose (k + 1)) =
      (3 * (2 * k - 1) + (2 * k - 4) * (k - 2)) * C := by
    calc (2 * k - 1) * (3 * C + (2 * k - 4) * (2 * k - 2).choose (k + 1))
        = 3 * (2 * k - 1) * C + (2 * k - 4) * ((2 * k - 1) * (2 * k - 2).choose (k + 1)) := by ring
      _ = 3 * (2 * k - 1) * C + (2 * k - 4) * ((k - 2) * C) := by rw [hratio]
      _ = (3 * (2 * k - 1) + (2 * k - 4) * (k - 2)) * C := by ring
  rw [hR] at hmul
  have hcoef : 3 * (2 * k - 1) + (2 * k - 4) * (k - 2) ≤ (2 * k - 1) * k := by
    zify [show 1 ≤ 2 * k by omega, show 4 ≤ 2 * k by omega, show 2 ≤ k by omega]
    nlinarith
  have hle : (3 * (2 * k - 1) + (2 * k - 4) * (k - 2)) * C ≤
      (2 * k - 1) * (k * C + 2) := by
    calc (3 * (2 * k - 1) + (2 * k - 4) * (k - 2)) * C
        ≤ (2 * k - 1) * k * C := Nat.mul_le_mul_right C hcoef
      _ ≤ (2 * k - 1) * (k * C + 2) := by nlinarith
  omega

end Arxiv250401364Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2504_01364.main) :=
  Arxiv250401364Disproof.counterexample
