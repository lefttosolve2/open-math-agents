import OMAStatements.S_arxiv_1810_08963
import Mathlib

-- Problem: the semigroup ({1, 3, 4, 6, 7}, ⊕_S, ≤) (arXiv 1810.08963, Example 4.15)
-- Upstream: formal-conjectures statements/arxiv-1810.08963.lean (declaration
-- OMA.S_arxiv_1810_08963.main)
-- (1), (2) are finite checks. (3): n × a is constant from n = 3 on, so the archimedean condition
-- is decidable with n ≤ 3, and blocks are found among the 32 subsets of S. (4): ∼_{1} is an
-- equivalence; moving one endpoint of a pair inside its ball keeps the distance in {3, 4}, since
-- 1 ⊕ 3 = 1 ⊕ 4 = 4, so the class {3, 4} or {6, 7} is the same for all pairs.

namespace OMA.Parxiv181008963

open OMA.S_arxiv_1810_08963

theorem times_four : ∀ a ∈ S, times 4 a = times 3 a := by decide +kernel

theorem times_stable (a : ℕ) (ha : a ∈ S) (n : ℕ) (hn : 3 ≤ n) : times n a = times 3 a := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge n 3 with h | h
    · have : n = 2 := by omega
      subst this
      rfl
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      show op (times (k + 1) a) a = times 3 a
      rw [ih h]
      exact times_four a ha

/-- The archimedean subsemigroup condition with `n ≤ 3`. -/
def Arch' (B : Finset ℕ) : Prop :=
  B ⊆ S ∧ (∀ a ∈ B, ∀ b ∈ B, op a b ∈ B) ∧ (∀ a ∈ B, ∀ b ∈ B, ∃ n ∈ Finset.Icc 1 3, b ≤ times n a)

instance (B : Finset ℕ) : Decidable (Arch' B) := by unfold Arch'; infer_instance

theorem arch_iff (B : Finset ℕ) : IsArchSubsemigroup B ↔ Arch' B := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun a ha b hb => ?_⟩
    obtain ⟨n, hn1, hn⟩ := h3 a ha b hb
    rcases Nat.lt_or_ge n 4 with h | h
    · exact ⟨n, Finset.mem_Icc.2 ⟨hn1, by omega⟩, hn⟩
    · exact ⟨3, by decide, times_stable a (h1 ha) n (by omega) ▸ hn⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun a ha b hb => ?_⟩
    obtain ⟨n, hn1, hn⟩ := h3 a ha b hb
    exact ⟨n, (Finset.mem_Icc.1 hn1).1, hn⟩

theorem blocks_dec : ∀ B ∈ S.powerset, ((Arch' B ∧ ∀ B' ∈ S.powerset, Arch' B' → B ⊆ B' → B' = B)
    ↔ (B = {1} ∨ B = {3, 4, 6, 7})) := by decide +kernel

theorem block_iff (B : Finset ℕ) : IsBlock B ↔ (B = {1} ∨ B = {3, 4, 6, 7}) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hBS : B ∈ S.powerset := Finset.mem_powerset.2 h1.1
    refine (blocks_dec B hBS).1 ⟨(arch_iff B).1 h1, fun B' _ hB' hsub => h2 B' ((arch_iff B').2 hB') hsub⟩
  · intro h
    have hBS : B ∈ S.powerset := by
      rcases h with rfl | rfl <;> decide
    obtain ⟨h1, h2⟩ := (blocks_dec B hBS).2 h
    refine ⟨(arch_iff B).2 h1, fun B' hB' hsub => h2 B' (Finset.mem_powerset.2 hB'.1)
      ((arch_iff B').1 hB') hsub⟩

theorem op_one_one : op 1 1 = 1 := by decide +kernel

theorem op_one_34 : ∀ c, (c = 3 ∨ c = 4) → op 1 c = 4 := by
  rintro c (rfl | rfl) <;> decide

theorem le_one_eq {c : ℕ} (hc : c ∈ S) (h : c ≤ 1) : c = 1 := by
  simp [S] at hc
  omega

section metric

variable {A : Type} {d : A → A → ℕ} (hd : IsSMetric d)
include hd

theorem sim_symm {u v : A} (h : sim1 d u v) : sim1 d v u := by
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr (hd.2.1 v u ▸ h)

theorem sim_trans {x y z : A} (h1 : sim1 d x y) (h2 : sim1 d y z) : sim1 d x z := by
  rcases h1 with rfl | h1
  · exact h2
  rcases h2 with rfl | h2
  · exact Or.inr h1
  by_cases hxz : x = z
  · exact Or.inl hxz
  by_cases hxy : x = y
  · subst hxy; exact Or.inr h2
  by_cases hyz : y = z
  · subst hyz; exact Or.inr h1
  right
  have e1 := le_one_eq (hd.1 x y hxy) h1
  have e2 := le_one_eq (hd.1 y z hyz) h2
  have := hd.2.2 x y z hxy hyz hxz
  rw [e1, e2, op_one_one] at this
  exact this

/-- Moving the first endpoint inside its ball keeps the distance in `{3, 4}`. -/
theorem move {x x' y : A} (hxx : sim1 d x x') (hy : ¬ sim1 d x y) (hy' : ¬ sim1 d x' y)
    (h : d x y = 3 ∨ d x y = 4) : d x' y = 3 ∨ d x' y = 4 := by
  rcases hxx with rfl | hxx
  · exact h
  by_cases hne : x' = x
  · subst hne; exact h
  have hxy : x ≠ y := fun e => hy (Or.inl e)
  have hx'y : x' ≠ y := fun e => hy' (Or.inl e)
  have e1 : d x' x = 1 := le_one_eq (hd.1 x' x hne) (hd.2.1 x' x ▸ hxx)
  have := hd.2.2 x' x y hne hxy hx'y
  rw [e1, op_one_34 _ h] at this
  have hS := hd.1 x' y hx'y
  have h1 : ¬ d x' y ≤ 1 := fun e => hy' (Or.inr e)
  simp [S] at hS
  omega

theorem not_sim_of_ball {u0 v0 u v : A} (hb : ball d u0 ≠ ball d v0) (hu : u ∈ ball d u0)
    (hv : v ∈ ball d v0) : ¬ sim1 d u v := by
  intro h
  apply hb
  have h0 : sim1 d u0 v0 := sim_trans hd (sim_trans hd hu h) (sim_symm hd hv)
  ext w
  constructor
  · intro hw; exact sim_trans hd (sim_symm hd h0) hw
  · intro hw; exact sim_trans hd h0 hw

end metric

end OMA.Parxiv181008963

open OMA.Parxiv181008963 OMA.S_arxiv_1810_08963 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1810_08963.main := by
  refine ⟨by decide +kernel, by decide +kernel, block_iff, ?_⟩
  intro A d hd u0 v0 hb
  by_cases h : ∃ u ∈ ball d u0, ∃ v ∈ ball d v0, d u v = 3 ∨ d u v = 4
  · left
    obtain ⟨u, hu, v, hv, huv⟩ := h
    intro u' hu' v' hv'
    have huu : sim1 d u u' := sim_trans hd (sim_symm hd hu) hu'
    have hvv : sim1 d v v' := sim_trans hd (sim_symm hd hv) hv'
    have h1 : d u' v = 3 ∨ d u' v = 4 := move hd huu (not_sim_of_ball hd hb hu hv)
      (not_sim_of_ball hd hb hu' hv) huv
    have h2 : d v u' = 3 ∨ d v u' = 4 := by rw [hd.2.1]; exact h1
    have h3 : d v' u' = 3 ∨ d v' u' = 4 := move hd hvv
      (fun e => not_sim_of_ball hd hb hu' hv (sim_symm hd e))
      (fun e => not_sim_of_ball hd hb hu' hv' (sim_symm hd e)) h2
    rw [hd.2.1]
    exact h3
  · right
    intro u hu v hv
    have hne : u ≠ v := fun e => not_sim_of_ball hd hb hu hv (Or.inl e)
    have hS := hd.1 u v hne
    have h1 : ¬ d u v ≤ 1 := fun e => not_sim_of_ball hd hb hu hv (Or.inr e)
    have h34 : ¬ (d u v = 3 ∨ d u v = 4) := fun e => h ⟨u, hu, v, hv, e⟩
    simp [S] at hS
    omega
