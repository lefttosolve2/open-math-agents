import OMAStatements.S_mo_233317
import Mathlib

open OMA.S_mo_233317

namespace MO233317Proof

/-- A Khalimsky line on the naturals with an extra point at infinity. -/
def Sp : Type := Option ℕ

def IsOp (S : Set Sp) : Prop :=
  (∀ m : ℕ, m % 2 = 0 → (some m : Sp) ∈ S →
      (some (m + 1) : Sp) ∈ S ∧ (1 ≤ m → (some (m - 1) : Sp) ∈ S)) ∧
  ((none : Sp) ∈ S → ∃ N : ℕ, ∀ m : ℕ, N ≤ m → m % 2 = 1 → (some m : Sp) ∈ S)

instance topSp : TopologicalSpace Sp where
  IsOpen := IsOp
  isOpen_univ := ⟨fun _ _ _ => ⟨trivial, fun _ => trivial⟩, fun _ => ⟨0, fun _ _ _ => trivial⟩⟩
  isOpen_inter s t hs ht :=
    ⟨fun m hm h => ⟨⟨(hs.1 m hm h.1).1, (ht.1 m hm h.2).1⟩,
      fun h1 => ⟨(hs.1 m hm h.1).2 h1, (ht.1 m hm h.2).2 h1⟩⟩,
     fun h => by
      obtain ⟨N1, h1⟩ := hs.2 h.1
      obtain ⟨N2, h2⟩ := ht.2 h.2
      exact ⟨max N1 N2, fun m hm ho =>
        ⟨h1 m (le_of_max_le_left hm) ho, h2 m (le_of_max_le_right hm) ho⟩⟩⟩
  isOpen_sUnion F hF :=
    ⟨fun m hm h => by
      obtain ⟨s, hsF, hs⟩ := h
      exact ⟨⟨s, hsF, ((hF s hsF).1 m hm hs).1⟩, fun h1 => ⟨s, hsF, ((hF s hsF).1 m hm hs).2 h1⟩⟩,
     fun h => by
      obtain ⟨s, hsF, hs⟩ := h
      obtain ⟨N, hN⟩ := (hF s hsF).2 hs
      exact ⟨N, fun m hm ho => ⟨s, hsF, hN m hm ho⟩⟩⟩

lemma isOpen_iff' (S : Set Sp) : IsOpen S ↔ IsOp S := Iff.rfl

/-- The block `{c - 1, c, c + 1}`. -/
def A (c : ℕ) : Set Sp := {x | ∃ m : ℕ, x = some m ∧ c ≤ m + 1 ∧ m ≤ c + 1}
/-- Outside the block `{c - 2, ..., c + 2}`. -/
def B (c : ℕ) : Set Sp := {x | ∀ m : ℕ, x = some m → ¬ (c ≤ m + 2 ∧ m ≤ c + 2)}

lemma mem_A (c m : ℕ) : (some m : Sp) ∈ A c ↔ c ≤ m + 1 ∧ m ≤ c + 1 := by
  simp only [A]
  constructor
  · rintro ⟨k, hk, h⟩; cases hk; exact h
  · intro h; exact ⟨m, rfl, h⟩

lemma none_not_A (c : ℕ) : (none : Sp) ∉ A c := by
  rintro ⟨k, hk, _⟩; cases hk

lemma mem_B (c m : ℕ) : (some m : Sp) ∈ B c ↔ ¬ (c ≤ m + 2 ∧ m ≤ c + 2) := by
  simp only [B]
  constructor
  · intro h; exact h m rfl
  · intro h k hk; cases hk; exact h

lemma none_B (c : ℕ) : (none : Sp) ∈ B c := by
  intro k hk; cases hk

lemma open_A (c : ℕ) (hc : c % 2 = 0) : IsOpen (A c) := by
  refine ⟨fun m hm h => ?_, fun h => absurd h (none_not_A c)⟩
  rw [mem_A] at h
  refine ⟨(mem_A _ _).2 (by omega), fun _ => (mem_A _ _).2 (by omega)⟩

lemma open_B (c : ℕ) (hc : c % 2 = 0) : IsOpen (B c) := by
  refine ⟨fun m hm h => ?_, fun _ => ⟨c + 3, fun m hm _ => (mem_B _ _).2 (by omega)⟩⟩
  rw [mem_B] at h
  refine ⟨(mem_B _ _).2 (by omega), fun _ => (mem_B _ _).2 (by omega)⟩

lemma sep (c : ℕ) (hc : c % 2 = 0) (S : Set Sp)
    (hS : ∀ m : ℕ, (some m : Sp) ∈ S → c ≤ m + 2 → m ≤ c + 2 → c ≤ m + 1 ∧ m ≤ c + 1)
    (x y : S) (hx : x.1 ∈ A c) (hy : y.1 ∉ A c) :
    (ConnectedComponents.mk x : ConnectedComponents S) ≠ ConnectedComponents.mk y := by
  intro hxy
  have hC : IsClopen {u : S | u.1 ∈ A c} := by
    refine ⟨?_, continuous_subtype_val.isOpen_preimage _ (open_A c hc)⟩
    have : {u : S | u.1 ∈ A c}ᶜ = {u : S | u.1 ∈ B c} := by
      ext ⟨u, hu⟩
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
      cases u with
      | none => exact ⟨fun _ => none_B c, fun _ => none_not_A c⟩
      | some m =>
        have := hS m hu
        constructor
        · intro h1
          exact (mem_B c m).2 (fun h2 => h1 ((mem_A c m).2 (this h2.1 h2.2)))
        · intro h1 h2
          have k := (mem_A c m).1 h2
          exact (mem_B c m).1 h1 ⟨by omega, by omega⟩
    rw [← isOpen_compl_iff, this]
    exact continuous_subtype_val.isOpen_preimage _ (open_B c hc)
  have h1 := hC.connectedComponent_subset (x := x) hx
  have h2 : y ∈ connectedComponent x := ConnectedComponents.coe_eq_coe'.1 hxy.symm
  exact hy (h1 h2)

lemma all_in (s : Set Sp) (hs : IsClopen s) (h0 : (some 0 : Sp) ∈ s) : s = Set.univ := by
  have hn : ∀ n : ℕ, (some n : Sp) ∈ s := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
      rcases Nat.even_or_odd n with he | ho
      · exact (hs.2.1 n (Nat.even_iff.1 he) ih).1
      · by_contra hc
        have hcO : IsOpen sᶜ := hs.1.isOpen_compl
        have := (hcO.1 (n + 1) (by rcases ho with ⟨k, hk⟩; omega) hc).2 (by omega)
        simp only [Nat.add_sub_cancel] at this
        exact this ih
  ext x
  simp only [Set.mem_univ, iff_true]
  cases x with
  | some n => exact hn n
  | none =>
    by_contra hc
    obtain ⟨N, hN⟩ := hs.1.isOpen_compl.2 hc
    exact hN (2 * N + 1) (by omega) (by omega) (hn _)

instance : PreconnectedSpace Sp := by
  rw [preconnectedSpace_iff_clopen]
  intro s hs
  by_cases h0 : (some 0 : Sp) ∈ s
  · exact Or.inr (all_in s hs h0)
  · left
    have := all_in sᶜ hs.compl h0
    rw [← Set.compl_univ, ← this, compl_compl]

def U : Set Sp := {x | ∀ m : ℕ, x = some m → m % 4 ≠ 2}
def V : Set Sp := {x | ∀ m : ℕ, x = some m → m % 4 ≠ 0}

lemma mem_U (m : ℕ) : (some m : Sp) ∈ U ↔ m % 4 ≠ 2 :=
  ⟨fun h => h m rfl, fun h k hk => by cases hk; exact h⟩
lemma mem_V (m : ℕ) : (some m : Sp) ∈ V ↔ m % 4 ≠ 0 :=
  ⟨fun h => h m rfl, fun h k hk => by cases hk; exact h⟩
lemma none_U : (none : Sp) ∈ U := fun _ h => by cases h
lemma none_V : (none : Sp) ∈ V := fun _ h => by cases h

lemma open_U : IsOpen U := by
  refine ⟨fun m hm h => ?_, fun _ => ⟨0, fun m _ ho => (mem_U m).2 (by omega)⟩⟩
  rw [mem_U] at h
  exact ⟨(mem_U _).2 (by omega), fun _ => (mem_U _).2 (by omega)⟩

lemma open_V : IsOpen V := by
  refine ⟨fun m hm h => ?_, fun _ => ⟨0, fun m _ ho => (mem_V m).2 (by omega)⟩⟩
  rw [mem_V] at h
  exact ⟨(mem_V _).2 (by omega), fun _ => (mem_V _).2 (by omega)⟩

lemma not_lc : ¬ LocallyConnectedSpace Sp := by
  intro hlc
  rw [locallyConnectedSpace_iff_subsets_isOpen_isConnected] at hlc
  obtain ⟨W, hWU, hWo, hW, hWc⟩ := hlc none U (open_U.mem_nhds none_U)
  obtain ⟨N, hN⟩ := hWo.2 hW
  set c := 4 * (N + 1)
  have hc : c % 2 = 0 := by omega
  have hcov : W ⊆ A c ∪ B c := by
    intro x hx
    cases x with
    | none => exact Or.inr (none_B c)
    | some m =>
      have hm := (mem_U m).1 (hWU hx)
      by_cases h : c ≤ m + 2 ∧ m ≤ c + 2
      · exact Or.inl ((mem_A c m).2 (by omega))
      · exact Or.inr ((mem_B c m).2 h)
  obtain ⟨z, hzW, hzA, hzB⟩ := hWc.isPreconnected (A c) (B c) (open_A c hc) (open_B c hc) hcov
      ⟨some (c + 1), hN _ (by omega) (by omega), (mem_A _ _).2 (by omega)⟩
      ⟨none, hW, none_B c⟩
  cases z with
  | none => exact none_not_A c hzA
  | some m =>
    have k := (mem_A c m).1 hzA
    exact (mem_B c m).1 hzB ⟨by omega, by omega⟩

end MO233317Proof

open MO233317Proof in
theorem OMA.solution : type_of% @OMA.S_mo_233317.main := by
  classical
  refine ⟨Sp, topSp, not_lc, U, V, open_U, open_V, ?_, ?_⟩
  · ext x
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    cases x with
    | none => exact Or.inl none_U
    | some m => by_cases h : m % 4 = 2
                · exact Or.inr ((mem_V m).2 (by omega))
                · exact Or.inl ((mem_U m).2 h)
  refine ⟨fun z => decide (z = ConnectedComponents.mk ⟨none, none_U⟩),
    fun z => decide (z = ConnectedComponents.mk ⟨none, none_V⟩), ?_, ?_⟩
  · intro y hu hv
    cases y with
    | none => simp
    | some n =>
      have hU := (mem_U n).1 hu
      have hV := (mem_V n).1 hv
      have h1 : (ConnectedComponents.mk ⟨some n, hu⟩ : ConnectedComponents U) ≠
          ConnectedComponents.mk ⟨none, none_U⟩ := by
        apply sep (if n % 4 = 1 then n - 1 else n + 1) (by split_ifs <;> omega) U
        · intro m hm h1 h2
          have := (mem_U m).1 hm
          split_ifs at h1 h2 ⊢ <;> omega
        · show (some n : Sp) ∈ A _
          rw [mem_A]; split_ifs <;> omega
        · exact none_not_A _
      have h2 : (ConnectedComponents.mk ⟨some n, hv⟩ : ConnectedComponents V) ≠
          ConnectedComponents.mk ⟨none, none_V⟩ := by
        apply sep (if n % 4 = 1 then n + 1 else n - 1) (by split_ifs <;> omega) V
        · intro m hm h1 h2
          have := (mem_V m).1 hm
          split_ifs at h1 h2 ⊢ <;> omega
        · show (some n : Sp) ∈ A _
          rw [mem_A]; split_ifs <;> omega
        · exact none_not_A _
      simp [h1, h2]
  · rintro ⟨h, hU, -⟩
    have e : @ConnectedComponents.mk Sp _ none = @ConnectedComponents.mk Sp _ (some 1) := by
      exact (ConnectedComponents.coe_eq_coe' (α := Sp)).2
        ((isPreconnected_univ (α := Sp)).subset_connectedComponent (Set.mem_univ _)
          (Set.mem_univ _))
    have h1 := hU ⟨none, none_U⟩
    have h2 := hU ⟨some 1, (mem_U 1).2 (by omega)⟩
    have h3 : (ConnectedComponents.mk ⟨some 1, (mem_U 1).2 (by omega)⟩ :
        ConnectedComponents U) ≠ ConnectedComponents.mk ⟨none, none_U⟩ := by
      apply sep 0 (by omega) U
      · intro m hm h1 h2
        have := (mem_U m).1 hm
        omega
      · show (some 1 : Sp) ∈ A 0
        rw [mem_A]; omega
      · exact none_not_A _
    simp only at h1 h2
    rw [e] at h1
    rw [h1] at h2
    simp [h3] at h2
