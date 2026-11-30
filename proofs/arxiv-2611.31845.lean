import OMAStatements.S_arxiv_2611_31845

/-!
# arxiv-2611.31845, Lemma 2.1: levels and triangles in a rooted tree

Children sets of distinct vertices are disjoint (a child determines its parent), so
`|level (n+1)| = ∑_{y ∈ level n} |children y| ≥ a |level n|`, whence `aᵏ |level m| ≤ |level (m+k)|`.
The parent map sends `level (n+1)` into `level n`, so `parent^[k]` sends `level h` into
`level (h-k)`, and `aᵏ |image| ≤ aᵏ |level (h-k)| ≤ |level h|`. For the triangle,
`|triangle| ≤ ∑_{i ≤ h} |level i| ≤ |level h| ∑_{m ≤ h} a^{-m} ≤ |level h| · a/(a-1)`.
-/

-- Problem: arXiv 2611.31845, Lemma 2.1 (levels and triangles in a rooted orientation of a tree)
-- Credit: @SulkBash

open OMA.S_arxiv_2611_31845 Finset

namespace ARX31845

variable {V : Type} [DecidableEq V] (parent : V → V) (children : V → Finset V)

lemma grow (a : ℕ) (hch : ∀ x, a ≤ (children x).card)
    (hpc : ∀ x y, y ∈ children x ↔ parent y = x) (x : V) (n : ℕ) :
    a * (level children x n).card ≤ (level children x (n + 1)).card := by
  show a * (level children x n).card ≤ ((level children x n).biUnion children).card
  rw [card_biUnion]
  · calc a * (level children x n).card = ∑ _y ∈ level children x n, a := by
          rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ y ∈ level children x n, (children y).card := sum_le_sum fun y _ => hch y
  · intro y₁ _ y₂ _ hne
    rw [Function.onFun, disjoint_left]
    intro z hz1 hz2
    exact hne (((hpc y₁ z).mp hz1).symm.trans ((hpc y₂ z).mp hz2))

lemma grow_pow (a : ℕ) (hch : ∀ x, a ≤ (children x).card)
    (hpc : ∀ x y, y ∈ children x ↔ parent y = x) (x : V) (m k : ℕ) :
    a ^ k * (level children x m).card ≤ (level children x (m + k)).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc a ^ (k + 1) * (level children x m).card = a * (a ^ k * (level children x m).card) := by
          ring
      _ ≤ a * (level children x (m + k)).card := Nat.mul_le_mul_left _ ih
      _ ≤ (level children x (m + k + 1)).card := grow parent children a hch hpc x _
      _ = (level children x (m + (k + 1))).card := by rw [Nat.add_assoc]

lemma parent_mem (hpc : ∀ x y, y ∈ children x ↔ parent y = x) (x : V) (n : ℕ) (y : V)
    (hy : y ∈ level children x (n + 1)) : parent y ∈ level children x n := by
  have hy' : y ∈ (level children x n).biUnion children := hy
  rw [mem_biUnion] at hy'
  obtain ⟨z, hz, hyz⟩ := hy'
  rw [(hpc z y).mp hyz]
  exact hz

lemma iter_mem (hpc : ∀ x y, y ∈ children x ↔ parent y = x) (x : V) :
    ∀ (k h : ℕ) (y : V), k ≤ h → y ∈ level children x h →
      parent^[k] y ∈ level children x (h - k) := by
  intro k
  induction k with
  | zero => intro h y _ hy; simpa using hy
  | succ k ih =>
    intro h y hk hy
    rw [Function.iterate_succ_apply]
    obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
    have := ih h' (parent y) (by omega) (parent_mem parent children hpc x h' y hy)
    rwa [show h' + 1 - (k + 1) = h' - k by omega]

end ARX31845

open ARX31845 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_31845.main := by
  intro V _ parent children a ha hch hpc x h
  have key : ∀ i ≤ h, a ^ (h - i) * (level children x i).card ≤ (level children x h).card := by
    intro i hi
    have := grow_pow parent children a hch hpc x i (h - i)
    rwa [show i + (h - i) = h by omega] at this
  constructor
  · intro k hk
    have hsub : (level children x h).image (parent^[k]) ⊆ level children x (h - k) := by
      intro z hz
      rw [mem_image] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      exact iter_mem parent children hpc x k h y hk hy
    calc a ^ k * ((level children x h).image (parent^[k])).card
        ≤ a ^ k * (level children x (h - k)).card := Nat.mul_le_mul_left _ (card_le_card hsub)
      _ ≤ (level children x h).card := by
          have := key (h - k) (by omega)
          rwa [show h - (h - k) = k by omega] at this
  · have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
    have hapos : (0 : ℚ) < a := by linarith
    set L := ((level children x h).card : ℚ) with hL
    have hcard : ((triangle children x h).card : ℚ) ≤ ∑ i ∈ range (h + 1), ((level children x i).card : ℚ) := by
      unfold triangle
      exact_mod_cast card_biUnion_le
    have hlev : ∀ i ∈ range (h + 1), ((level children x i).card : ℚ) ≤ L * (1 / (a : ℚ)) ^ (h - i) := by
      intro i hi
      have hi' : i ≤ h := by simp only [mem_range] at hi; omega
      have k1 := key i hi'
      have k2 : (a : ℚ) ^ (h - i) * (level children x i).card ≤ L := by rw [hL]; exact_mod_cast k1
      have hpow : (0 : ℚ) < (a : ℚ) ^ (h - i) := by positivity
      rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpow]
      linarith
    have hgeom : ∑ i ∈ range (h + 1), (1 / (a : ℚ)) ^ (h - i) ≤ (a : ℚ) / ((a : ℚ) - 1) := by
      have hr : ∑ i ∈ range (h + 1), (1 / (a : ℚ)) ^ (h - i) =
          ∑ m ∈ range (h + 1), (1 / (a : ℚ)) ^ m := by
        rw [← Finset.sum_range_reflect (fun m => (1 / (a : ℚ)) ^ m) (h + 1)]
        refine sum_congr rfl fun i hi => ?_
        simp only [mem_range] at hi
        congr 1
      rw [hr]
      have hx0 : (0 : ℚ) ≤ 1 / (a : ℚ) := by positivity
      have hx1 : 1 / (a : ℚ) < 1 := by rw [div_lt_one hapos]; linarith
      have hmul := geom_sum_mul (1 / (a : ℚ)) (h + 1)
      have hpow : (0 : ℚ) ≤ (1 / (a : ℚ)) ^ (h + 1) := by positivity
      have hS : (∑ m ∈ range (h + 1), (1 / (a : ℚ)) ^ m) * (1 - 1 / (a : ℚ)) ≤ 1 := by
        nlinarith
      have h1 : (0 : ℚ) < 1 - 1 / (a : ℚ) := by linarith
      have e : (a : ℚ) / ((a : ℚ) - 1) = 1 / (1 - 1 / (a : ℚ)) := by
        field_simp
      rw [e, le_div_iff₀ h1]
      linarith
    calc ((triangle children x h).card : ℚ)
        ≤ ∑ i ∈ range (h + 1), ((level children x i).card : ℚ) := hcard
      _ ≤ ∑ i ∈ range (h + 1), L * (1 / (a : ℚ)) ^ (h - i) := sum_le_sum hlev
      _ = L * ∑ i ∈ range (h + 1), (1 / (a : ℚ)) ^ (h - i) := by rw [mul_sum]
      _ ≤ L * ((a : ℚ) / ((a : ℚ) - 1)) := by
          apply mul_le_mul_of_nonneg_left hgeom
          positivity
      _ = (a : ℚ) / ((a : ℚ) - 1) * L := by ring
