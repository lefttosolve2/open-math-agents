import OMAStatements.S_mo_451965
import Mathlib

-- Proof of mo-451965
-- Credit: @shingokmg
-- Method: (→) a lt-maximal x makes `nextVal w = none` for every w ≥ x, so every value is 0 or
-- `nextVal u` for some u < x: finitely many. (←) with no maximum, `nextVal v` is defined and
-- exceeds v (the lt-maximum of {0,…,v}, which exists since a finite strict order is well-founded,
-- has its successor outside {0,…,v}), so the values are unbounded.

namespace OMA.P_mo_451965

open OMA.S_mo_451965

theorem nextVal_lt {lt : ℕ → ℕ → Prop} {x w v : ℕ} (hx : ∀ y, ¬ lt x y)
    (h : nextVal lt w = some v) : w < x := by
  by_contra hxw
  push Not at hxw
  unfold nextVal at h
  split_ifs at h with hh
  obtain ⟨m, hm⟩ := hh
  obtain ⟨l, -, hl⟩ := hm x hxw
  exact hx l hl

theorem exists_bound {lt : ℕ → ℕ → Prop} (hmax : ∀ x : ℕ, ∃ y : ℕ, lt x y) :
    ∀ v : ℕ, ∃ m : ℕ, ∀ k ≤ v, ∃ l < m, lt k l := by
  intro v
  induction v with
  | zero =>
    obtain ⟨y, hy⟩ := hmax 0
    exact ⟨y + 1, fun k hk => ⟨y, by omega, by rwa [Nat.le_zero.1 hk]⟩⟩
  | succ v ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨y, hy⟩ := hmax (v + 1)
    refine ⟨max m (y + 1), fun k hk => ?_⟩
    rcases Nat.lt_or_ge k (v + 1) with h | h
    · obtain ⟨l, hl, hkl⟩ := hm k (by omega)
      exact ⟨l, lt_of_lt_of_le hl (le_max_left _ _), hkl⟩
    · have : k = v + 1 := by omega
      subst this
      exact ⟨y, lt_of_lt_of_le (by omega) (le_max_right _ _), hy⟩

theorem nextVal_gt (lt : ℕ → ℕ → Prop) [IsStrictTotalOrder ℕ lt]
    (hmax : ∀ x : ℕ, ∃ y : ℕ, lt x y) (v : ℕ) :
    ∃ m, nextVal lt v = some m ∧ v < m := by
  have hex := exists_bound hmax v
  classical
  refine ⟨Nat.find hex, ?_, ?_⟩
  · unfold nextVal
    rw [dif_pos hex]
    congr
  · by_contra hle
    push Not at hle
    have spec := Nat.find_spec hex
    let r : {k : ℕ // k ≤ v} → {k : ℕ // k ≤ v} → Prop := fun a b => lt b.1 a.1
    have : IsTrans _ r :=
      ⟨fun a b c hab hbc => show lt c.1 a.1 from IsTrans.trans (r := lt) _ _ _ hbc hab⟩
    have : Std.Irrefl r := ⟨fun a h => (irrefl_of lt a.1) h⟩
    have wf : WellFounded r := Finite.wellFounded_of_trans_of_irrefl r
    obtain ⟨a, -, ha⟩ := wf.has_min Set.univ ⟨⟨0, Nat.zero_le _⟩, trivial⟩
    obtain ⟨l, hl, hal⟩ := spec a.1 a.2
    exact ha ⟨l, by omega⟩ trivial hal

theorem main_aux :
    ∀ (lt : ℕ → ℕ → Prop) [IsStrictTotalOrder ℕ lt],
      {v : ℕ | ∃ n : ℕ, seq lt n = some v}.Infinite ↔ ∀ x : ℕ, ∃ y : ℕ, lt x y := by
  intro lt _
  constructor
  · intro hinf
    by_contra hcon
    push Not at hcon
    obtain ⟨x, hx⟩ := hcon
    apply hinf
    refine Set.Finite.subset
      ((Set.finite_Iio x).image (fun u => (nextVal lt u).getD 0) |>.insert 0) ?_
    rintro v ⟨n, hn⟩
    cases n with
    | zero =>
      simp [seq] at hn
      exact Or.inl hn.symm
    | succ n =>
      simp only [seq] at hn
      obtain ⟨w, -, hw⟩ := Option.bind_eq_some_iff.1 hn
      exact Or.inr ⟨w, nextVal_lt hx hw, by simp [hw]⟩
  · intro hmax
    have key : ∀ n, ∃ v, seq lt n = some v ∧ n ≤ v := by
      intro n
      induction n with
      | zero => exact ⟨0, rfl, le_rfl⟩
      | succ n ih =>
        obtain ⟨v, hv, hnv⟩ := ih
        obtain ⟨m, hm, hvm⟩ := nextVal_gt lt hmax v
        exact ⟨m, by simp [seq, hv, hm], by omega⟩
    refine Set.infinite_of_not_bddAbove ?_
    rintro ⟨B, hB⟩
    obtain ⟨v, hv, hBv⟩ := key (B + 1)
    have := hB ⟨B + 1, hv⟩
    omega

end OMA.P_mo_451965

theorem OMA.solution : type_of% @OMA.S_mo_451965.main := OMA.P_mo_451965.main_aux
