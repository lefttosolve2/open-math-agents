import OMAStatements.S_arxiv_2412_09797
import Mathlib

namespace OMA.X_arxiv_2412_09797
open OMA.S_arxiv_2412_09797

section
variable {G : Type} [Monoid G] (n : ℕ) (σ : ℕ → G)
  (hc : ∀ i j, 1 ≤ i → j ≤ 2 * n → i + 2 ≤ j → σ i * σ j = σ j * σ i)
  (hb : ∀ i, 1 ≤ i → i + 1 ≤ 2 * n → σ i * σ (i + 1) * σ i = σ (i + 1) * σ i * σ (i + 1))

theorem eval_nil : eval σ [] = 1 := rfl
theorem eval_cons (a : ℕ) (l : List ℕ) : eval σ (a :: l) = σ a * eval σ l := by
  simp [eval]
theorem eval_append (l m : List ℕ) : eval σ (l ++ m) = eval σ l * eval σ m := by
  simp [eval]

include hc in
theorem commC (x : ℕ) (hx : x ≤ 2 * n) : ∀ l : List ℕ, (∀ j ∈ l, 1 ≤ j ∧ j + 2 ≤ x) →
    eval σ l * σ x = σ x * eval σ l := by
  intro l
  induction l with
  | nil => intro _; simp [eval]
  | cons a l ih =>
    intro h
    have ha := h a (by simp)
    rw [eval_cons, mul_assoc, ih (fun j hj => h j (by simp [hj])), ← mul_assoc,
      hc a x ha.1 hx ha.2, mul_assoc]

include hc hb in
theorem shiftD (x : ℕ) (hx : 1 ≤ x) : ∀ d : ℕ, x + 1 + d ≤ 2 * n →
    eval σ (List.range' 1 (x + 1 + d)) * σ x = σ (x + 1) * eval σ (List.range' 1 (x + 1 + d)) := by
  intro d
  induction d with
  | zero =>
    intro hk
    have hsplit : List.range' 1 (x + 1 + 0) = List.range' 1 (x - 1) ++ [x, x + 1] := by
      have e : x + 1 + 0 = (x - 1) + 1 + 1 := by omega
      rw [e, List.range'_concat, List.range'_concat]
      have e2 : 1 + 1 * (x - 1) = x := by omega
      have e3 : 1 + 1 * (x - 1 + 1) = x + 1 := by omega
      rw [e2, e3]; simp; omega
    rw [hsplit, eval_append]
    have hA := commC n σ hc (x + 1) (by omega) (List.range' 1 (x - 1)) (by
      intro j hj; rw [List.mem_range'_1] at hj; omega)
    simp only [eval, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hA ⊢
    rw [mul_assoc, mul_assoc, ← mul_assoc (σ x), hb x hx (by omega), ← mul_assoc, ← mul_assoc,
      ← mul_assoc, hA]
    simp only [mul_assoc]
  | succ d ih =>
    intro hk
    have e : x + 1 + (d + 1) = (x + 1 + d) + 1 := by omega
    rw [e, List.range'_concat, eval_append]
    have e2 : 1 + 1 * (x + 1 + d) = x + 2 + d := by omega
    rw [e2]
    have hcm : σ (x + 2 + d) * σ x = σ x * σ (x + 2 + d) := (hc x (x + 2 + d) hx (by omega) (by omega)).symm
    have ih' := ih (by omega)
    simp only [eval, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hcm ih' ⊢
    rw [mul_assoc, hcm, ← mul_assoc, ih', mul_assoc]

include hc hb in
theorem forwardP (hn : 1 ≤ 2 * n) : ∀ rest : List ℕ, ∀ k : ℕ, 1 ≤ k → k ≤ 2 * n →
    (∀ j ∈ rest, 1 < j ∧ j ≤ 2 * n) →
    ∃ w, (∀ i ∈ w, 1 ≤ i ∧ i ≤ 2 * n) ∧ w.length = k + rest.length ∧
      eval σ w = eval σ (List.range' 1 k ++ rest) ∧ outcome n w := by
  intro rest
  induction rest with
  | nil =>
    intro k hk1 hk2 _
    refine ⟨List.range' 1 k, ?_, by simp, by simp, Or.inl ⟨k, hk1, hk2, rfl⟩⟩
    intro i hi; rw [List.mem_range'_1] at hi; omega
  | cons x rest ih =>
    intro k hk1 hk2 hr
    have hx := hr x (by simp)
    have hr' : ∀ j ∈ rest, 1 < j ∧ j ≤ 2 * n := fun j hj => hr j (by simp [hj])
    have hbase : ∀ i ∈ List.range' 1 k ++ x :: rest, 1 ≤ i ∧ i ≤ 2 * n := by
      intro i hi
      rcases List.mem_append.mp hi with h | h
      · rw [List.mem_range'_1] at h; omega
      · rcases List.mem_cons.mp h with h | h
        · omega
        · have := hr' i h; omega
    have hshape : ∀ y, 1 < y → y ≤ 2 * n →
        (∀ i ∈ y :: (List.range' 1 k ++ rest), 1 ≤ i ∧ i ≤ 2 * n) ∧
        outcome n (y :: (List.range' 1 k ++ rest)) := by
      intro y hy1 hy2
      constructor
      · intro i hi
        rcases List.mem_cons.mp hi with h | h
        · omega
        · rcases List.mem_append.mp h with h | h
          · rw [List.mem_range'_1] at h; omega
          · have := hr' i h; omega
      · right; right
        refine ⟨[y], List.range' 2 (k - 1) ++ rest, ?_, by simp, by simp; omega, ?_⟩
        · have e : List.range' 1 k = 1 :: List.range' 2 (k - 1) := by
            have e1 : k = (k - 1) + 1 := by omega
            rw [e1, List.range'_succ]; simp
          rw [e]; simp
        · intro h
          rcases List.mem_append.mp h with h | h
          · rw [List.mem_range'_1] at h; omega
          · have := hr' 1 h; omega
    rcases lt_trichotomy x k with hlt | heq | hgt
    · -- x < k: shift
      refine ⟨(x + 1) :: (List.range' 1 k ++ rest), (hshape (x + 1) (by omega) (by omega)).1,
        by simp; omega, ?_, (hshape (x + 1) (by omega) (by omega)).2⟩
      have hD := shiftD n σ hc hb x (by omega) (k - x - 1) (by omega)
      have e : x + 1 + (k - x - 1) = k := by omega
      rw [e] at hD
      rw [eval_cons, eval_append, eval_append, eval_cons, ← mul_assoc, ← mul_assoc, hD]
    · -- square
      subst heq
      refine ⟨List.range' 1 x ++ x :: rest, hbase, by simp, rfl, Or.inr (Or.inl ?_)⟩
      refine ⟨List.range' 1 (x - 1), rest, x, hx.1, hx.2, ?_⟩
      have e : List.range' 1 x = List.range' 1 (x - 1) ++ [x] := by
        have e1 : x = (x - 1) + 1 := by omega
        conv_lhs => rw [e1]
        rw [List.range'_concat]
        have e2 : 1 + 1 * (x - 1) = x := by omega
        rw [e2]
      rw [e]; simp
    · rcases Nat.lt_or_ge (k + 1) x with hgt2 | hle
      · -- commute to front
        refine ⟨x :: (List.range' 1 k ++ rest), (hshape x hx.1 hx.2).1, by simp; omega, ?_,
          (hshape x hx.1 hx.2).2⟩
        have hC := commC n σ hc x hx.2 (List.range' 1 k) (by
          intro j hj; rw [List.mem_range'_1] at hj; omega)
        rw [eval_cons, eval_append, eval_append, eval_cons, ← mul_assoc, ← mul_assoc, hC]
      · -- x = k + 1: extend
        have hxk : x = k + 1 := by omega
        subst hxk
        obtain ⟨w, h1, h2, h3, h4⟩ := ih (k + 1) (by omega) hx.2 hr'
        refine ⟨w, h1, by simp [h2]; omega, ?_, h4⟩
        rw [h3, List.range'_concat]
        simp [Nat.add_comm 1 k]
end

end OMA.X_arxiv_2412_09797

open OMA.X_arxiv_2412_09797 OMA.S_arxiv_2412_09797 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2412_09797.main := by
  intro G _ n σ hc hb hn tail htail
  constructor
  · obtain ⟨w, h1, h2, h3, h4⟩ := forwardP n σ hc hb hn tail 1 le_rfl hn htail
    exact ⟨w, h1, by simp [h2]; omega, by rw [h3]; rfl, h4⟩
  · -- mirror in the opposite monoid
    let τ : ℕ → Gᵐᵒᵖ := fun i => MulOpposite.op (σ i)
    have hc' : ∀ i j, 1 ≤ i → j ≤ 2 * n → i + 2 ≤ j → τ i * τ j = τ j * τ i := by
      intro i j h1 h2 h3
      simp only [τ, ← MulOpposite.op_mul, hc i j h1 h2 h3]
    have hb' : ∀ i, 1 ≤ i → i + 1 ≤ 2 * n →
        τ i * τ (i + 1) * τ i = τ (i + 1) * τ i * τ (i + 1) := by
      intro i h1 h2
      simp only [τ, ← MulOpposite.op_mul]
      congr 1
      rw [← mul_assoc, hb i h1 h2, mul_assoc]
    have hevr : ∀ l : List ℕ, eval τ l = MulOpposite.op (eval σ l.reverse) := by
      intro l
      simp only [eval, τ]
      rw [MulOpposite.op_list_prod]
      simp [List.map_reverse]
      rfl
    have htr : ∀ j ∈ tail.reverse, 1 < j ∧ j ≤ 2 * n := fun j hj => htail j (List.mem_reverse.mp hj)
    obtain ⟨w, h1, h2, h3, h4⟩ := forwardP n τ hc' hb' hn tail.reverse 1 le_rfl hn htr
    refine ⟨w.reverse, fun i hi => h1 i (List.mem_reverse.mp hi), by simp [h2]; omega, ?_,
      by simpa using h4⟩
    have h3' : eval τ w = eval τ (1 :: tail.reverse) := by rw [h3]; rfl
    rw [hevr, hevr] at h3'
    have := congrArg MulOpposite.unop h3'
    simpa using this
