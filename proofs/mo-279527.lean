import OMAStatements.S_mo_279527

-- Coins 0, 1, 2, 3 go to piles 0, 1, 2, 3; every later coin goes to a lightest pile. The
-- invariant: every pile `b` contains a coin `c` (the last one put there) with
-- weight(b) - w c ≤ weight(a) for every pile `a`, since `b` was lightest when `c` arrived
-- and pile weights only grow.

namespace OMA.P_mo_279527

open Finset

/-- Weight of pile `b` among the coins `0, …, k-1`. -/
noncomputable def S (W : ℕ → ℝ) (g : ℕ → Fin 4) (k : ℕ) (b : Fin 4) : ℝ :=
  ∑ x ∈ range k, if g x = b then W x else 0

theorem S_succ (W : ℕ → ℝ) (g : ℕ → Fin 4) (k : ℕ) (b : Fin 4) :
    S W g (k + 1) b = S W g k b + if g k = b then W k else 0 := by
  unfold S
  rw [sum_range_succ]

theorem S_update (W : ℕ → ℝ) (g : ℕ → Fin 4) (k : ℕ) (m b : Fin 4) :
    S W (Function.update g k m) k b = S W g k b := by
  unfold S
  refine sum_congr rfl fun x hx => ?_
  rw [Function.update_of_ne (Nat.ne_of_lt (mem_range.1 hx))]

theorem S_nonneg (W : ℕ → ℝ) (hW : ∀ x, 0 ≤ W x) (g : ℕ → Fin 4) (k : ℕ) (b : Fin 4) :
    0 ≤ S W g k b :=
  sum_nonneg fun x _ => by split_ifs <;> simp [hW x]

theorem invariant (W : ℕ → ℝ) (hW : ∀ x, 0 ≤ W x) (k : ℕ) (hk : 4 ≤ k) :
    ∃ g : ℕ → Fin 4, ∀ b, ∃ c < k, g c = b ∧ ∀ a, S W g k b - W c ≤ S W g k a := by
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨fun x => ⟨x % 4, Nat.mod_lt _ (by norm_num)⟩, fun b => ⟨b.val, b.isLt,
      Fin.ext (Nat.mod_eq_of_lt b.isLt), fun a => ?_⟩⟩
    have h : ∀ b : Fin 4, S W (fun x => ⟨x % 4, Nat.mod_lt _ (by norm_num)⟩) 4 b = W b.val := by
      intro b
      fin_cases b <;> simp [S, sum_range_succ, Fin.ext_iff]
    rw [h b, sub_self, h a]
    exact hW _
  | succ k hk ih =>
    obtain ⟨g, hg⟩ := ih
    obtain ⟨m, -, hm⟩ := exists_min_image (univ : Finset (Fin 4)) (S W g k) univ_nonempty
    refine ⟨Function.update g k m, fun b => ?_⟩
    have hS : ∀ b, S W (Function.update g k m) (k + 1) b =
        S W g k b + if m = b then W k else 0 := by
      intro b
      rw [S_succ, S_update, Function.update_self]
    by_cases hb : m = b
    · subst hb
      refine ⟨k, Nat.lt_succ_self k, Function.update_self .., fun a => ?_⟩
      rw [hS, hS, if_pos rfl]
      have h1 := hm a (mem_univ a)
      have h2 : (0 : ℝ) ≤ if m = a then W k else 0 := by split_ifs <;> simp [hW k]
      linarith
    · obtain ⟨c, hc, hcb, hca⟩ := hg b
      refine ⟨c, Nat.lt_succ_of_lt hc, ?_, fun a => ?_⟩
      · rw [Function.update_of_ne (Nat.ne_of_lt hc), hcb]
      · rw [hS, hS, if_neg hb]
        have h1 := hca a
        have h2 : (0 : ℝ) ≤ if m = a then W k else 0 := by split_ifs <;> simp [hW k]
        linarith

end OMA.P_mo_279527

open OMA.P_mo_279527 in
theorem OMA.solution : type_of% @OMA.S_mo_279527.main := by
  intro n hn w hw
  let W : ℕ → ℝ := fun x => if h : x < n then w ⟨x, h⟩ else 0
  have hW : ∀ x, 0 ≤ W x := by
    intro x
    simp only [W]
    split_ifs
    · exact hw _
    · exact le_refl 0
  obtain ⟨g, hg⟩ := invariant W hW n hn
  have key : ∀ b : Fin 4, (∑ x : Fin n, if g x.val = b then w x else 0) = S W g n b := by
    intro b
    rw [S, ← Fin.sum_univ_eq_sum_range (fun x => if g x = b then W x else 0) n]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [W, x.isLt]
  refine ⟨fun x => g x.val, fun a b => ?_⟩
  obtain ⟨c, hc, hcb, hca⟩ := hg b
  refine ⟨⟨c, hc⟩, hcb, ?_⟩
  have e1 := key a
  have e2 := key b
  have hwc : w ⟨c, hc⟩ = W c := by simp [W, hc]
  show (∑ x : Fin n, if g x.val = b then w x else 0) - w ⟨c, hc⟩ ≤
    ∑ x : Fin n, if g x.val = a then w x else 0
  rw [e1, e2, hwc]
  exact hca a
