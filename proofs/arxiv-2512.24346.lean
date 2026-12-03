import OMAStatements.S_arxiv_2512_24346
import Mathlib

open OMA.S_arxiv_2512_24346

namespace OMA.P_arxiv_2512_24346

/-- Prepend a first block `k + 1` to a composition of `n - k`. -/
def consC (n : ℕ) (x : Σ k : Fin (n + 1), Composition (n - k)) : Composition (n + 1) where
  blocks := (x.1.val + 1) :: x.2.blocks
  blocks_pos := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · omega
    · exact x.2.blocks_pos hi
  blocks_sum := by
    have h1 := x.2.blocks_sum
    have h2 := x.1.isLt
    simp only [List.sum_cons, h1]
    omega

theorem consC_bijective (n : ℕ) : Function.Bijective (consC n) := by
  constructor
  · rintro ⟨k₁, c₁⟩ ⟨k₂, c₂⟩ h
    have hb := congrArg Composition.blocks h
    simp only [consC, List.cons.injEq, Nat.add_right_cancel_iff] at hb
    obtain ⟨hk, hc⟩ := hb
    have : k₁ = k₂ := Fin.ext hk
    subst this
    have : c₁ = c₂ := Composition.ext hc
    subst this
    rfl
  · rintro ⟨bl, hpos, hsum⟩
    cases bl with
    | nil => simp at hsum
    | cons h t =>
      have hh : 0 < h := hpos (List.mem_cons_self)
      have ht : t.sum = n - (h - 1) := by simp only [List.sum_cons] at hsum; omega
      refine ⟨⟨⟨h - 1, by simp only [List.sum_cons] at hsum; omega⟩,
        ⟨t, fun hi => hpos (List.mem_cons_of_mem _ hi), ht⟩⟩, ?_⟩
      apply Composition.ext
      simp only [consC, List.cons.injEq, and_true]
      omega

/-- Sum over compositions of the product of `g` over the blocks. -/
def G (g : ℕ → ℚ) (n : ℕ) : ℚ := ∑ c : Composition n, (c.blocks.map g).prod

theorem G_succ (g : ℕ → ℚ) (n : ℕ) :
    G g (n + 1) = ∑ k : Fin (n + 1), g (k + 1) * G g (n - k) := by
  unfold G
  simp only [Finset.mul_sum]
  rw [← Fintype.sum_sigma' (fun (k : Fin (n + 1)) (c : Composition (n - k)) =>
    g (k + 1) * (c.blocks.map g).prod)]
  refine (Fintype.sum_bijective (consC n) (consC_bijective n) _ _ ?_).symm
  intro x
  simp [consC]

theorem G_zero (g : ℕ → ℚ) : G g 0 = 1 := by
  unfold G
  have hc : ∀ c : Composition 0, (c.blocks.map g).prod = 1 := by
    rintro ⟨bl, hpos, hsum⟩
    cases bl with
    | nil => rfl
    | cons a t =>
      have := hpos (List.mem_cons_self)
      simp only [List.sum_cons] at hsum
      omega
  rw [Finset.sum_congr rfl (fun c _ => hc c), Finset.sum_const, Finset.card_univ,
    composition_card]
  simp

/-- The weight of a block: `(-1)^(j-1) / j!`. -/
def g (j : ℕ) : ℚ := (-1 : ℚ) ^ (j - 1) / (j.factorial : ℚ)

theorem alt_choose (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ k * ((n + 1).choose (k + 1) : ℚ) = 1 := by
  have h := @Int.alternating_sum_range_choose (n + 1)
  rw [if_neg (by omega), Finset.sum_range_succ'] at h
  have h' : ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * ((n + 1).choose (k + 1) : ℤ) = 1 := by
    have e : ∀ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (k + 1) * ((n + 1).choose (k + 1) : ℤ) =
        -((-1 : ℤ) ^ k * ((n + 1).choose (k + 1) : ℤ)) := by
      intro k _; ring
    rw [Finset.sum_congr rfl e, Finset.sum_neg_distrib] at h
    simp at h
    linarith
  exact_mod_cast h'

theorem key (n : ℕ) :
    ∑ k : Fin (n + 1), g (k + 1) * (1 / ((n - k).factorial : ℚ)) = 1 / ((n + 1).factorial : ℚ) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => g (k + 1) * (1 / ((n - k).factorial : ℚ))) (n + 1)]
  rw [eq_div_iff (by positivity), Finset.sum_mul]
  conv_rhs => rw [← alt_choose n]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hc := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ hk')
  have e : n + 1 - (k + 1) = n - k := by omega
  rw [e] at hc
  have hc' : ((n + 1).choose (k + 1) : ℚ) * ((k + 1).factorial : ℚ) * ((n - k).factorial : ℚ) =
      ((n + 1).factorial : ℚ) := by exact_mod_cast hc
  simp only [g, Nat.add_sub_cancel]
  rw [← hc']
  field_simp

theorem G_g (n : ℕ) : G g n = 1 / (n.factorial : ℚ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [G_zero]
    | succ n =>
      rw [G_succ, ← key n]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [ih (n - k) (by omega)]

theorem length_le_sum (l : List ℕ) (hl : ∀ i ∈ l, 0 < i) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := hl a List.mem_cons_self
    have := ih (fun i hi => hl i (List.mem_cons_of_mem _ hi))
    simp only [List.length_cons, List.sum_cons]
    omega

theorem term_eq (l : List ℕ) (hl : ∀ i ∈ l, 0 < i) :
    (-1 : ℚ) ^ (l.sum - l.length) / ((l.map Nat.factorial).prod : ℚ) = (l.map g).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := hl a List.mem_cons_self
    have ht : ∀ i ∈ t, 0 < i := fun i hi => hl i (List.mem_cons_of_mem _ hi)
    have hle := length_le_sum t ht
    have e : (a :: t).sum - (a :: t).length = (a - 1) + (t.sum - t.length) := by
      simp only [List.length_cons, List.sum_cons]
      omega
    rw [e, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ← ih ht, pow_add]
    push_cast
    rw [mul_div_mul_comm]
    rfl

end OMA.P_arxiv_2512_24346

open OMA.P_arxiv_2512_24346 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2512_24346.main := by
  intro m _
  rw [← G_g m]
  unfold G
  refine Finset.sum_congr rfl (fun c _ => ?_)
  have e : m - c.length = c.blocks.sum - c.blocks.length := by
    rw [c.blocks_sum]
  rw [e]
  exact term_eq c.blocks (fun i hi => c.blocks_pos hi)
