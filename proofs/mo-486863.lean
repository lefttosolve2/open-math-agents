import OMAStatements.S_mo_486863
import Mathlib

-- Problem: mo-486863
-- Upstream: https://mathoverflow.net/questions/486863
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_486863

open OMA.S_mo_486863
open scoped BigOperators

lemma sum_eq {n : Nat} (f : Fin n → ℚ) :
    sumFinQ f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFinQ]
  | succ n ih => rw [sumFinQ, ih, Fin.sum_univ_castSucc]

lemma dot_eq {d : Nat} (u v : Vec d) :
    dotQ u v = ∑ j, u j * v j := sum_eq _

lemma dot_neg {d : Nat} (R : RootSys d) (α : Fin R.numRoots) (x : Vec d) :
    dotQ (R.roots (R.negIdx α)) x = -dotQ (R.roots α) x := by
  simp only [dot_eq, R.roots_neg, neg_mul, Finset.sum_neg_distrib]

lemma dot_add_root {d : Nat} (R : RootSys d) (α β γ : Fin R.numRoots)
    (h : ∀ j, R.roots α j + R.roots β j = R.roots γ j) (x : Vec d) :
    dotQ (R.roots γ) x = dotQ (R.roots α) x + dotQ (R.roots β) x := by
  simp only [dot_eq, ← h, add_mul, Finset.sum_add_distrib]

lemma dot_sub {d : Nat} (u x y : Vec d) :
    dotQ u (vecSub x y) = dotQ u x - dotQ u y := by
  simp only [dot_eq, vecSub, mul_sub, Finset.sum_sub_distrib]

lemma dot_add {d : Nat} (u x y : Vec d) :
    dotQ u (vecAdd x y) = dotQ u x + dotQ u y := by
  simp only [dot_eq, vecAdd, mul_add, Finset.sum_add_distrib]

lemma ceil_eq (q : ℚ) : ratCeil q = ⌈q⌉ := (Rat.ceil_def' q).symm

lemma jump_bound {d : Nat} (R : RootSys d) (x : Vec d)
    (f : Fin R.numRoots → ℚ) (α : Fin R.numRoots) :
    f α - dotQ (R.roots α) x ≤ (rootJump R x f α : ℚ) := by
  rw [rootJump, ceil_eq]
  exact Int.le_ceil _

lemma opp_bound {d : Nat} (R : RootSys d) (x : Vec d)
    (f : Fin R.numRoots → ℚ) (α : Fin R.numRoots) :
    f α + f (R.negIdx α) ≤ ((rootJump R x f α + rootJump R x f (R.negIdx α) : ℤ) : ℚ) := by
  have h₁ := jump_bound R x f α
  have h₂ := jump_bound R x f (R.negIdx α)
  rw [dot_neg] at h₂
  rw [Int.cast_add]
  linarith

lemma pair_zero {d : Nat} (R : RootSys d) (x : Vec d) (f : Fin R.numRoots → ℚ)
    (α : Fin R.numRoots) (h : 0 ≤ f α + f (R.negIdx α)) :
    rootJump R x f α + rootJump R x f (R.negIdx α) = 0 ↔
      f (R.negIdx α) = -f α ∧ ∃ m : ℤ, f α - dotQ (R.roots α) x = (m : ℚ) := by
  constructor
  · intro hz
    have hb := opp_bound R x f α
    rw [hz, Int.cast_zero] at hb
    have hf : f (R.negIdx α) = -f α := by linarith
    refine ⟨hf, rootJump R x f α, ?_⟩
    have h₁ := jump_bound R x f α
    have h₂ := jump_bound R x f (R.negIdx α)
    rw [dot_neg, hf] at h₂
    have hzq := congrArg (fun m : ℤ => (m : ℚ)) hz
    simp only [Int.cast_add, Int.cast_zero] at hzq
    linarith
  · rintro ⟨hf, m, hm⟩
    have hm' : f (R.negIdx α) - dotQ (R.roots (R.negIdx α)) x = ((-m) : ℤ) := by
      rw [dot_neg, hf, Int.cast_neg]
      linarith
    simp only [rootJump, ceil_eq, hm, hm', Int.ceil_intCast, add_neg_cancel]

lemma additive_of_odd {d : Nat} (R : RootSys d) (f₀ : ℚ) (f : Fin R.numRoots → ℚ)
    (hc : IsConcave R f₀ f) (hf : ∀ α, f (R.negIdx α) = -f α)
    (α β γ : Fin R.numRoots) (h : ∀ j, R.roots α j + R.roots β j = R.roots γ j) :
    f γ = f α + f β := by
  have h₁ := hc.2.2 α β γ h
  have hn : ∀ j, R.roots (R.negIdx α) j + R.roots (R.negIdx β) j = R.roots (R.negIdx γ) j := by
    intro j
    simp only [R.roots_neg]
    linarith [h j]
  have h₂ := hc.2.2 _ _ _ hn
  rw [hf, hf, hf] at h₂
  linarith

lemma represented {d : Nat} (R : RootSys d) (f₀ : ℚ) (f : Fin R.numRoots → ℚ)
    (hc : IsConcave R f₀ f) (hf : ∀ α, f (R.negIdx α) = -f α) :
    ∃ y : Vec d, ∀ α, f α = dotQ (R.roots α) y := by
  let y : Vec d := fun j => ∑ k : Fin R.rank, f (R.simple k) * R.coweight k j
  refine ⟨y, ?_⟩
  have hs (k : Fin R.rank) : dotQ (R.roots (R.simple k)) y = f (R.simple k) := by
    calc
      dotQ (R.roots (R.simple k)) y =
          ∑ j : Fin d, ∑ l : Fin R.rank,
            f (R.simple l) * (R.roots (R.simple k) j * R.coweight l j) := by
        rw [dot_eq]
        apply Finset.sum_congr rfl
        intro j hj
        simp only [y, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l hl
        ring
      _ = ∑ l : Fin R.rank, f (R.simple l) * dotQ (R.roots (R.simple k)) (R.coweight l) := by
        rw [Finset.sum_comm]
        simp only [dot_eq, Finset.mul_sum]
      _ = f (R.simple k) := by
        simp only [R.simple_coweight_dual, mul_ite, mul_one, mul_zero]
        simp
  intro α
  induction R.generated α with
  | of_simple k => exact (hs k).symm
  | of_neg h ih => rw [hf, dot_neg, ih]
  | of_add h₁ h₂ hadd ih₁ ih₂ =>
    rw [additive_of_odd R f₀ f hc hf _ _ _ hadd, dot_add_root R _ _ _ hadd, ih₁, ih₂]

lemma reductive_iff {d : Nat} (R : RootSys d) (x : Vec d) (f₀ : ℚ)
    (f : Fin R.numRoots → ℚ) (hc : IsConcave R f₀ f) :
    IsSpecialFiberReductive R x f₀ f ↔
      f₀ = 0 ∧ (∀ α, f (R.negIdx α) = -f α) ∧
        (∀ α, ∃ m : ℤ, f α - dotQ (R.roots α) x = (m : ℚ)) := by
  have hn (α : Fin R.numRoots) : 0 ≤ f α + f (R.negIdx α) := hc.1.trans (hc.2.1 α)
  constructor
  · rintro ⟨h₀, hj⟩
    exact ⟨h₀, fun α => ((pair_zero R x f α (hn α)).mp (hj α)).1,
      fun α => ((pair_zero R x f α (hn α)).mp (hj α)).2⟩
  · rintro ⟨h₀, hf, hm⟩
    exact ⟨h₀, fun α => (pair_zero R x f α (hn α)).mpr ⟨hf α, hm α⟩⟩

lemma zero_concave {d : Nat} (R : RootSys d) : IsConcave R 0 (fun _ => 0) := by
  simp [IsConcave]

lemma parahoric {d : Nat} (R : RootSys d) (x : Vec d) :
    IsSpecialFiberReductive R x 0 (fun _ => 0) ↔ IsHyperspecial R x := by
  rw [reductive_iff R x 0 (fun _ => 0) (zero_concave R)]
  constructor
  · intro h α
    obtain ⟨m, hm⟩ := h.2.2 α
    simp only [zero_sub] at hm
    refine ⟨-m, ?_⟩
    rw [Int.cast_neg]
    linarith
  · intro h
    refine ⟨rfl, fun _ => by simp, ?_⟩
    intro α
    obtain ⟨m, hm⟩ := h α
    exact ⟨-m, by simp only [zero_sub, hm, Int.cast_neg]⟩

lemma shifted (d : Nat) (R : RootSys d) (x y : Vec d) (f₀ : ℚ) (f : Fin R.numRoots → ℚ)
    (hc : IsConcave R f₀ f) :
    IsConcave R f₀ (fun α => f α + dotQ (R.roots α) y) ∧
      ∀ α, rootJump R (vecAdd x y) (fun β => f β + dotQ (R.roots β) y) α = rootJump R x f α := by
  refine ⟨⟨hc.1, ?_, ?_⟩, ?_⟩
  · intro α
    change f₀ ≤ (f α + dotQ (R.roots α) y) + (f (R.negIdx α) + dotQ (R.roots (R.negIdx α)) y)
    rw [dot_neg]
    linarith [hc.2.1 α]
  · intro α β γ h
    change f γ + dotQ (R.roots γ) y ≤ (f α + dotQ (R.roots α) y) + (f β + dotQ (R.roots β) y)
    rw [dot_add_root R α β γ h]
    linarith [hc.2.2 α β γ h]
  · intro α
    simp only [rootJump, dot_add]
    congr 1
    ring

lemma rep_criterion {d : Nat} (R : RootSys d) (x : Vec d) (f₀ : ℚ)
    (f : Fin R.numRoots → ℚ) (hc : IsConcave R f₀ f) :
    IsSpecialFiberReductive R x f₀ f ↔
      f₀ = 0 ∧ ∃ y : Vec d, (∀ α, f α = dotQ (R.roots α) y) ∧
        IsHyperspecial R (vecSub x y) ∧
        (∀ α, rootJump R x f α = rootJump R (vecSub x y) (fun _ => 0) α) := by
  constructor
  · intro hr
    obtain ⟨h₀, hf, hm⟩ := (reductive_iff R x f₀ f hc).mp hr
    obtain ⟨y, hy⟩ := represented R f₀ f hc hf
    refine ⟨h₀, y, hy, ?_, ?_⟩
    · intro α
      obtain ⟨m, hm'⟩ := hm α
      refine ⟨-m, ?_⟩
      rw [dot_sub, Int.cast_neg]
      linarith [hy α]
    · intro α
      simp only [rootJump, dot_sub, hy, zero_sub]
      congr 1
      ring
  · rintro ⟨h₀, y, hy, hh, hj⟩
    have hr := (parahoric R (vecSub x y)).mpr hh
    exact ⟨h₀, fun α => by rw [hj α, hj (R.negIdx α)]; exact hr.2 α⟩

lemma part_one : Part1 := by
  intro d R x f₀ f
  refine ⟨?_, parahoric R x⟩
  intro hc α
  have h := (hc.1.trans (hc.2.1 α)).trans (opp_bound R x f α)
  exact_mod_cast h

lemma part_two : Part2 := by
  intro d R x f₀ f hc
  exact ⟨reductive_iff R x f₀ f hc, rep_criterion R x f₀ f hc⟩

lemma part_three : Part3 := by
  intro d R x y f₀ f hc
  refine ⟨?_, shifted d R x y f₀ f hc⟩
  intro hz
  have hf (α : Fin R.numRoots) : f (R.negIdx α) = -f α := by linarith [hz α]
  refine ⟨?_, additive_of_odd R f₀ f hc hf⟩
  intro hn
  let α : Fin R.numRoots := ⟨0, hn⟩
  linarith [hc.1, hc.2.1 α, hz α]

lemma part_four : Part4 := by
  intro d R x f₀ f
  constructor
  · intro h hr
    linarith [hr.1]
  · rintro ⟨α, h⟩ hr
    have hb := opp_bound R x f α
    rw [hr.2 α, Int.cast_zero] at hb
    linarith

end OMA.Aux_mo_486863

theorem OMA.solution : type_of% @OMA.S_mo_486863.main := by
  exact ⟨OMA.Aux_mo_486863.part_one, OMA.Aux_mo_486863.part_two,
    OMA.Aux_mo_486863.part_three, OMA.Aux_mo_486863.part_four⟩
