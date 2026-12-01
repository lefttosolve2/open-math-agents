import OMAStatements.S_wp_square_packing_in_a_square

-- Problem: Square packing in a square
-- Credit: @cappuch (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. (No forbidden tactics used.)

/-!
# Twelve axis-aligned unit squares need side length four

Proof strategy (elementary, discrete — no measure theory):

(⇐) If `4 ≤ a`, the 4 × 3 grid of corner points `(i, j)` with `i < 4`, `j < 3`
    gives 12 squares inside `[0, a]²` with the required separation.

(⇒) Suppose `fits a p`.  Map each corner to the pair of floors
    `(⌊(p i).1⌋, ⌊(p i).2⌋)`.  If two distinct squares had the same pair of
    floors then both coordinates would differ by `< 1`, contradicting the
    separation hypothesis; so the map is injective.  The boundary conditions
    put every floor pair inside the box `[0, ⌊a⌋-1]²`, which has
    `⌊a⌋²` elements.  Hence `12 ≤ ⌊a⌋²`, so `⌊a⌋ ≥ 4`, and then `a ≥ 4`.
-/

namespace OMA.S_wp_square_packing_in_a_square

namespace PackingAux



lemma abs_lt_one_of_floor_eq (x y : ℝ) (h : ⌊x⌋ = ⌊y⌋) : |x - y| < 1 := by
  have hx1 : ((⌊x⌋ : ℤ) : ℝ) ≤ x := Int.floor_le x
  have hx2 : x < ((⌊x⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one x
  have hy1 : ((⌊y⌋ : ℤ) : ℝ) ≤ y := Int.floor_le y
  have hy2 : y < ((⌊y⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one y
  have hcast : ((⌊x⌋ : ℤ) : ℝ) = ((⌊y⌋ : ℤ) : ℝ) := by rw [h]
  rw [abs_lt]; constructor <;> linarith

lemma one_le_abs_sub_nat (m n : ℕ) (h : m ≠ n) : (1:ℝ) ≤ |(m:ℝ) - (n:ℝ)| := by
  have key : ∀ a b : ℕ, a < b → (1:ℝ) ≤ |(a:ℝ) - (b:ℝ)| := by
    intro a b hab
    have hle : ((b:ℝ) - (a:ℝ)) = ((b - a : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub (le_of_lt hab)]; ring
    have hpos : 0 < b - a := Nat.sub_pos_of_lt hab
    have h1 : (1:ℝ) ≤ ((b - a : ℕ) : ℝ) := by exact_mod_cast hpos
    have habs : |(a:ℝ) - (b:ℝ)| = ((b - a : ℕ) : ℝ) := by
      rw [show (a:ℝ) - (b:ℝ) = -((b:ℝ) - (a:ℝ)) by ring, abs_neg, hle,
          abs_of_nonneg (by positivity)]
    rw [habs]; exact h1
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact key m n hlt
  · rw [abs_sub_comm]; exact key n m hgt

def gx (k : Fin 12) : ℕ := k.val % 4
def gy (k : Fin 12) : ℕ := k.val / 4

lemma gx_lt (k : Fin 12) : gx k < 4 := Nat.mod_lt _ (by norm_num)
lemma gy_lt (k : Fin 12) : gy k < 3 := by
  have hk : k.val < 12 := k.isLt
  have h : k.val / 4 < 3 := by omega
  simpa [gy] using h
lemma val_eq (k : Fin 12) : k.val = gx k + 4 * gy k := by
  have h : k.val = k.val % 4 + 4 * (k.val / 4) := by
    have := Nat.div_add_mod k.val 4; omega
  simpa [gx, gy] using h

def gridPoint (k : Fin 12) : ℝ × ℝ := (Nat.cast (gx k), Nat.cast (gy k))

lemma gridPoint_bounds (a : ℝ) (ha : 4 ≤ a) (k : Fin 12) :
    0 ≤ (gridPoint k).1 ∧ (gridPoint k).1 + 1 ≤ a ∧
    0 ≤ (gridPoint k).2 ∧ (gridPoint k).2 + 1 ≤ a := by
  have h1 : ((gx k : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (by have := gx_lt k; omega)
  have h2 : ((gy k : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (by have := gy_lt k; omega)
  have h3 : (0:ℝ) ≤ ((gx k : ℕ) : ℝ) := by positivity
  have h4 : (0:ℝ) ≤ ((gy k : ℕ) : ℝ) := by positivity
  have e1 : (gridPoint k).1 = ((gx k : ℕ) : ℝ) := rfl
  have e2 : (gridPoint k).2 = ((gy k : ℕ) : ℝ) := rfl
  rw [e1, e2]
  exact ⟨h3, by linarith, h4, by linarith⟩

lemma gridPoint_sep (k l : Fin 12) (h : k ≠ l) :
    1 ≤ |(gridPoint k).1 - (gridPoint l).1| ∨ 1 ≤ |(gridPoint k).2 - (gridPoint l).2| := by
  by_cases hx : gx k = gx l
  · right
    have hvl : k.val ≠ l.val := by
      intro hc; exact h (Fin.ext hc)
    have hy : gy k ≠ gy l := by
      intro hc
      apply hvl
      rw [val_eq k, val_eq l, hx, hc]
    have e1 : (gridPoint k).2 = ((gy k : ℕ) : ℝ) := rfl
    have e2 : (gridPoint l).2 = ((gy l : ℕ) : ℝ) := rfl
    rw [e1, e2]; exact one_le_abs_sub_nat (gy k) (gy l) hy
  · left
    have e1 : (gridPoint k).1 = ((gx k : ℕ) : ℝ) := rfl
    have e2 : (gridPoint l).1 = ((gx l : ℕ) : ℝ) := rfl
    rw [e1, e2]; exact one_le_abs_sub_nat (gx k) (gx l) hx

lemma floor_pair_inj (p : Fin 12 → ℝ × ℝ)
    (hsep : ∀ i j, i ≠ j → 1 ≤ |(p i).1 - (p j).1| ∨ 1 ≤ |(p i).2 - (p j).2|) :
    Function.Injective (fun i => (⌊(p i).1⌋, ⌊(p i).2⌋)) := by
  intro i j hij
  simp only [Prod.mk.injEq] at hij
  by_contra hne
  obtain ⟨h1, h2⟩ := hij
  have e1 := abs_lt_one_of_floor_eq (p i).1 (p j).1 h1
  have e2 := abs_lt_one_of_floor_eq (p i).2 (p j).2 h2
  rcases hsep i j hne with hs | hs <;> linarith

theorem key (a : ℝ) (p : Fin 12 → ℝ × ℝ)
    (hb : ∀ i, 0 ≤ (p i).1 ∧ (p i).1 + 1 ≤ a ∧ 0 ≤ (p i).2 ∧ (p i).2 + 1 ≤ a)
    (hsep : ∀ i j, i ≠ j → 1 ≤ |(p i).1 - (p j).1| ∨ 1 ≤ |(p i).2 - (p j).2|) :
    4 ≤ a := by
  set K : ℤ := ⌊a⌋ with hK
  have hinj := floor_pair_inj p hsep
  -- each floor lies in Icc 0 (K-1)
  have hxmem : ∀ i, (⌊(p i).1⌋, ⌊(p i).2⌋) ∈ (Finset.Icc (0:ℤ) (K-1)) ×ˢ (Finset.Icc (0:ℤ) (K-1)) := by
    intro i
    obtain ⟨h1, h2, h3, h4⟩ := hb i
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    have f1 : 0 ≤ ⌊(p i).1⌋ := by
      rw [Int.le_floor]; exact_mod_cast h1
    have f2 : ⌊(p i).1⌋ ≤ K - 1 := by
      have : ⌊(p i).1⌋ ≤ ⌊a - 1⌋ := Int.floor_le_floor (by linarith)
      rw [Int.floor_sub_one] at this
      exact hK.symm ▸ this
    have f3 : 0 ≤ ⌊(p i).2⌋ := by
      rw [Int.le_floor]; exact_mod_cast h3
    have f4 : ⌊(p i).2⌋ ≤ K - 1 := by
      have : ⌊(p i).2⌋ ≤ ⌊a - 1⌋ := Int.floor_le_floor (by linarith)
      rw [Int.floor_sub_one] at this
      exact hK.symm ▸ this
    exact ⟨⟨f1, f2⟩, ⟨f3, f4⟩⟩
  -- card bound: image of univ ⊆ box
  have hsub : (Finset.univ.image (fun i => (⌊(p i).1⌋, ⌊(p i).2⌋)))
      ⊆ (Finset.Icc (0:ℤ) (K-1)) ×ˢ (Finset.Icc (0:ℤ) (K-1)) := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact hxmem i
  have hcx := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcx
  have hc1 : (Finset.Icc (0:ℤ) (K-1)).card = K.toNat := by
    rw [Int.card_Icc]
    congr 1
    ring
  rw [Finset.card_product] at hcx
  simp only [hc1] at hcx
  have hcard : 12 ≤ K.toNat * K.toNat := hcx
  have h4 : 4 ≤ K.toNat := by nlinarith [hcard]
  have hKn : (4:ℤ) ≤ K := by
    have hcast : (4:ℤ) ≤ (K.toNat : ℤ) := by exact_mod_cast h4
    have h0 : (0:ℤ) ≤ K := by omega
    have hto : (K.toNat : ℤ) = K := Int.toNat_of_nonneg h0
    omega
  have hle : ((K : ℤ) : ℝ) ≤ a := by
    have := Int.floor_le a
    rw [← hK] at this
    exact this
  have hKr : (4:ℝ) ≤ (K:ℝ) := by exact_mod_cast hKn
  linarith


end PackingAux

theorem main_aux : ∀ (a : ℝ), (∃ p, fits a p) ↔ 4 ≤ a := by
  intro a
  constructor
  · rintro ⟨p, hb, hsep⟩
    exact PackingAux.key a p hb hsep
  · intro ha
    refine ⟨PackingAux.gridPoint, ?_, ?_⟩
    · exact fun i => PackingAux.gridPoint_bounds a ha i
    · exact fun i j h => PackingAux.gridPoint_sep i j h

end OMA.S_wp_square_packing_in_a_square

theorem OMA.solution : type_of% @OMA.S_wp_square_packing_in_a_square.main :=
  OMA.S_wp_square_packing_in_a_square.main_aux
