import OMAReductions.R_Erdos207_erdos_207_R1

/-!
# The spreading step of reduction `Erdos207.erdos_207.R1` is false

`H2` claims that in *every* Steiner triple system on `n` points (`n` large, `n % 6 ∈ {1, 3}`)
any `j ≤ g` blocks span at least `j + 3` points. The projective triple systems refute it: on
`2^k - 1` points, label point `i` by `i + 1 ∈ [1, 2^k)` and take the triples `{a, b, c}` whose
labels xor to zero. This is a Steiner triple system for every `k`, and it contains the Pasch
configuration `{1,2,3}, {1,4,5}, {2,5,7}, {3,4,7}`: four blocks on only six points. With
`g = 4` and `n = 2^(2m+1) - 1 ≡ 1 (mod 6)` this contradicts `H2` for arbitrarily large `n`.
-/

-- Credit: @s-m-a-r-t-ism

namespace E207D
open Finset

theorem xr1 (A B : ℕ) : A ^^^ (A ^^^ B) = B := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
theorem xr2 (A B : ℕ) : B ^^^ (A ^^^ B) = A := by
  rw [Nat.xor_comm A B, xr1]
theorem xr3 (A B : ℕ) : (A ^^^ B) ^^^ A = B := by
  rw [Nat.xor_comm, xr1]
theorem xr4 (A B : ℕ) : (A ^^^ B) ^^^ B = A := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

variable {k : ℕ}

/-- the point whose label (`index + 1`) is the xor of the labels of `a` and `b` -/
def third (a b : Fin (2 ^ k - 1)) : Fin (2 ^ k - 1) :=
  ⟨((a.val + 1) ^^^ (b.val + 1)) - 1, by
    have ha := a.isLt; have hb := b.isLt
    have : (a.val + 1) ^^^ (b.val + 1) < 2 ^ k := Nat.xor_lt_two_pow (by omega) (by omega)
    omega⟩

theorem third_eq {a b w : Fin (2 ^ k - 1)} (h : w.val + 1 = (a.val + 1) ^^^ (b.val + 1)) :
    third a b = w := by
  apply Fin.ext
  simp only [third]
  omega

theorem third_val {a b : Fin (2 ^ k - 1)} (h : a ≠ b) :
    (third a b).val + 1 = (a.val + 1) ^^^ (b.val + 1) := by
  have : (a.val + 1) ^^^ (b.val + 1) ≠ 0 := by
    rw [Ne, Nat.xor_eq_zero_iff]
    intro h'
    exact h (Fin.ext (by omega))
  simp only [third]
  omega

def blk (a b : Fin (2 ^ k - 1)) : Finset (Fin (2 ^ k - 1)) := {a, b, third a b}

def STS (k : ℕ) : Finset (Finset (Fin (2 ^ k - 1))) :=
  ((univ ×ˢ univ).filter (fun p : Fin (2 ^ k - 1) × Fin (2 ^ k - 1) => p.1 ≠ p.2)).image
    (fun p => blk p.1 p.2)

theorem third_ne_left {a b : Fin (2 ^ k - 1)} (h : a ≠ b) : third a b ≠ a := by
  intro e
  have h1 := third_val h
  rw [e] at h1
  have : (a.val + 1) ^^^ ((a.val + 1) ^^^ (b.val + 1)) = (a.val + 1) ^^^ (a.val + 1) := by rw [← h1]
  rw [xr1, Nat.xor_self] at this
  omega

theorem third_ne_right {a b : Fin (2 ^ k - 1)} (h : a ≠ b) : third a b ≠ b := by
  intro e
  have h1 := third_val h
  rw [e] at h1
  have : (b.val + 1) ^^^ ((a.val + 1) ^^^ (b.val + 1)) = (b.val + 1) ^^^ (b.val + 1) := by rw [← h1]
  rw [xr2, Nat.xor_self] at this
  omega

theorem blk_card {a b : Fin (2 ^ k - 1)} (h : a ≠ b) : (blk a b).card = 3 := by
  have h1 := third_ne_left h
  have h2 := third_ne_right h
  simp only [blk]
  rw [card_insert_of_notMem (by simp [h, Ne.symm h1]), card_pair (Ne.symm h2)]

/-- any two distinct points of a block determine it -/
theorem blk_eq {a b x y : Fin (2 ^ k - 1)} (hab : a ≠ b) (hxy : x ≠ y)
    (hx : x ∈ blk a b) (hy : y ∈ blk a b) : blk a b = blk x y := by
  have hc := third_val hab
  have key : third x y ∈ blk a b := by
    simp only [blk, mem_insert, mem_singleton] at hx hy ⊢
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hxy
      | (right; right; apply third_eq; rw [hc]; done)
      | (right; right; apply third_eq; rw [hc, Nat.xor_comm]; done)
      | (right; left; apply third_eq; rw [hc, xr1]; done)
      | (right; left; apply third_eq; rw [hc, xr3]; done)
      | (left; apply third_eq; rw [hc, xr2]; done)
      | (left; apply third_eq; rw [hc, xr4]; done)
  apply (eq_of_subset_of_card_le _ _).symm
  · intro z hz
    simp only [blk, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact key
  · rw [blk_card hab, blk_card hxy]

theorem sts_design (k : ℕ) : (STS k).IsBlockDesign 2 3 := by
  refine ⟨?_, ?_⟩
  · intro e he
    simp only [STS, mem_image, mem_filter] at he
    obtain ⟨⟨a, b⟩, ⟨_, hab⟩, rfl⟩ := he
    exact blk_card hab
  · intro S hS
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hS
    refine ⟨blk x y, ⟨?_, ?_⟩, ?_⟩
    · simp only [STS, mem_image, mem_filter, mem_product, mem_univ, true_and]
      exact ⟨(x, y), hxy, rfl⟩
    · intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp [blk]
    · rintro e ⟨he, hsub⟩
      simp only [STS, mem_image, mem_filter, mem_product, mem_univ, true_and] at he
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := he
      exact blk_eq hab hxy (hsub (by simp)) (hsub (by simp))

theorem pow_mod6 (m : ℕ) : 2 ^ (2 * m + 1) % 6 = 2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, pow_add]
    norm_num
    omega

theorem blk_map (h7 : 7 ≤ 2 ^ k - 1) (i j l : Fin 7) (hij : i ≠ j)
    (hx : l.val + 1 = (i.val + 1) ^^^ (j.val + 1)) :
    ({i, j, l} : Finset (Fin 7)).map (Fin.castLEEmb h7) ∈ STS k := by
  simp only [STS, mem_image, mem_filter, mem_product, mem_univ, true_and]
  refine ⟨(Fin.castLEEmb h7 i, Fin.castLEEmb h7 j), ?_, ?_⟩
  · simpa using hij
  · simp only [blk, map_insert, map_singleton]
    rw [third_eq (w := Fin.castLEEmb h7 l) (by simpa using hx)]

theorem refute : ¬ OMA.R_Erdos207_erdos_207_R1.H2 := by
  intro h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h 4 (by norm_num))
  have hk : N ≤ 2 ^ (2 * (N + 1) + 1) - 1 := by
    have := Nat.lt_two_pow_self (n := 2 * (N + 1) + 1)
    omega
  have h7 : 7 ≤ 2 ^ (2 * (N + 1) + 1) - 1 := by
    have : 2 ^ 3 ≤ 2 ^ (2 * (N + 1) + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hmod : (2 ^ (2 * (N + 1) + 1) - 1) % 6 = 1 := by
    have := pow_mod6 (N + 1)
    omega
  have hall := hN _ hk (Or.inl hmod) (STS _) (sts_design _)
  let e : Fin 7 ↪ Fin (2 ^ (2 * (N + 1) + 1) - 1) := Fin.castLEEmb h7
  let F : Finset (Fin 7) ↪ Finset (Fin (2 ^ (2 * (N + 1) + 1) - 1)) :=
    ⟨fun s => s.map e, map_injective e⟩
  let E7 : Finset (Finset (Fin 7)) := {{0, 1, 2}, {0, 3, 4}, {1, 4, 6}, {2, 3, 6}}
  have hE : E7.map F ⊆ STS _ := by
    intro s hs
    simp only [mem_map] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    simp only [E7, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact blk_map h7 0 1 2 (by decide) (by decide)
    · exact blk_map h7 0 3 4 (by decide) (by decide)
    · exact blk_map h7 1 4 6 (by decide) (by decide)
    · exact blk_map h7 2 3 6 (by decide) (by decide)
  have hc : (E7.map F).card = 4 := by rw [card_map]; decide
  have h1 := hall (E7.map F) hE (by omega) (by omega)
  have hsub : (E7.map F).biUnion id ⊆ ({0, 1, 2, 3, 4, 6} : Finset (Fin 7)).map e := by
    apply biUnion_subset.mpr
    intro s hs
    simp only [mem_map] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    apply map_subset_map.mpr
    simp only [E7, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> decide
  have h2 := card_le_card hsub
  rw [card_map] at h2
  have h6 : ({0, 1, 2, 3, 4, 6} : Finset (Fin 7)).card = 6 := by decide
  omega

end E207D

theorem OMA.disproof : ¬ (OMA.R_Erdos207_erdos_207_R1.H2) := E207D.refute
