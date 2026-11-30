import OMAReductions.R_Erdos197_erdos_197_R1_H2_R1

-- Credit: @Oceanswave
/-! Proves `Erdos197.erdos_197.R1.H2.R1.H1`: extracts rank-sorted injective enumerations `u, v`
of the two infinite color classes via `Nat.nth` on `r '' {x | c x = b}` and translates rank
non-betweenness on `(x, x + d, x + 2 * d)` into 3-AP avoidance for both sequences. -/

open Set
open scoped Classical

namespace OMA.R_Erdos197_erdos_197_R1_H2_R1

private lemma extract_class (c : ℕ → Bool) (r : ℕ → ℕ) (b : Bool)
    (hr : Function.Injective r)
    (hinf : ∀ N : ℕ, ∃ x ≥ N, c x = b) :
    ∃ u : ℕ → ℕ,
      Function.Injective u ∧
      (∀ x : ℕ, (∃ i : ℕ, u i = x) ↔ c x = b) ∧
      StrictMono (r ∘ u) := by
  let S : Set ℕ := {x : ℕ | c x = b}
  have hS_inf : S.Infinite := by
    rw [Set.infinite_iff_exists_gt]
    intro N
    obtain ⟨x, hxge, hcx⟩ := hinf (N + 1)
    exact ⟨x, hcx, by omega⟩
  have hImg_inf : (r '' S).Infinite := hS_inf.image hr.injOn
  have hmem : ∀ i : ℕ, Nat.nth (· ∈ r '' S) i ∈ r '' S :=
    fun i => Nat.nth_mem_of_infinite hImg_inf i
  let u : ℕ → ℕ := fun i => Classical.choose (hmem i)
  have hu_spec : ∀ i : ℕ, u i ∈ S ∧ r (u i) = Nat.nth (· ∈ r '' S) i :=
    fun i => Classical.choose_spec (hmem i)
  have hmono : StrictMono (r ∘ u) := by
    intro i j hij
    change r (u i) < r (u j)
    rw [(hu_spec i).2, (hu_spec j).2]
    exact Nat.nth_strictMono hImg_inf hij
  have hu_inj : Function.Injective u :=
    fun i j hij => hmono.injective (congrArg r hij)
  have hrange : ∀ x : ℕ, (∃ i : ℕ, u i = x) ↔ c x = b := by
    intro x
    constructor
    · rintro ⟨i, rfl⟩
      exact (hu_spec i).1
    · intro hcx
      have hrx : r x ∈ r '' S := ⟨x, hcx, rfl⟩
      let i := Nat.count (· ∈ r '' S) (r x)
      have hnth : Nat.nth (· ∈ r '' S) i = r x := Nat.nth_count hrx
      have hru : r (u i) = r x := (hu_spec i).2.trans hnth
      exact ⟨i, hr hru⟩
  exact ⟨u, hu_inj, hrange, hmono⟩

private lemma no_3ap_of_rank (c : ℕ → Bool) (r u : ℕ → ℕ) (b : Bool)
    (hu_inj : Function.Injective u)
    (hu_col : ∀ i : ℕ, c (u i) = b)
    (hmono : StrictMono (r ∘ u))
    (havoid : ∀ x d : ℕ, 1 ≤ d → c x = c (x + d) → c (x + d) = c (x + 2 * d) →
      ¬ (r x < r (x + d) ∧ r (x + d) < r (x + 2 * d)) ∧
      ¬ (r (x + 2 * d) < r (x + d) ∧ r (x + d) < r x)) :
    ∀ i j k : ℕ, i < j → j < k → u i + u k ≠ 2 * u j := by
  intro i j k hij hjk heq
  have hne : u i ≠ u k := fun h => ne_of_lt (lt_trans hij hjk) (hu_inj h)
  have hrij : r (u i) < r (u j) := hmono hij
  have hrjk : r (u j) < r (u k) := hmono hjk
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · set d := u j - u i
    have hd : 1 ≤ d := by omega
    have huj : u j = u i + d := by omega
    have huk : u k = u i + 2 * d := by omega
    have hc1 : c (u i) = c (u i + d) := by rw [← huj, hu_col i, hu_col j]
    have hc2 : c (u i + d) = c (u i + 2 * d) := by rw [← huj, ← huk, hu_col j, hu_col k]
    have h1 := (havoid (u i) d hd hc1 hc2).1
    rw [← huj, ← huk] at h1
    exact h1 ⟨hrij, hrjk⟩
  · set d := u j - u k
    have hd : 1 ≤ d := by omega
    have huj : u j = u k + d := by omega
    have hui : u i = u k + 2 * d := by omega
    have hc1 : c (u k) = c (u k + d) := by rw [← huj, hu_col k, hu_col j]
    have hc2 : c (u k + d) = c (u k + 2 * d) := by rw [← huj, ← hui, hu_col j, hu_col i]
    have h2 := (havoid (u k) d hd hc1 hc2).2
    rw [← huj, ← hui] at h2
    exact h2 ⟨hrij, hrjk⟩

end OMA.R_Erdos197_erdos_197_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos197_erdos_197_R1_H2_R1.H1 := by
  rintro ⟨c, r, _, hr, hinf, havoid⟩
  obtain ⟨u, hu_inj, hu_range, hu_mono⟩ :=
    OMA.R_Erdos197_erdos_197_R1_H2_R1.extract_class c r false hr (fun N => (hinf N).1)
  obtain ⟨v, hv_inj, hv_range, hv_mono⟩ :=
    OMA.R_Erdos197_erdos_197_R1_H2_R1.extract_class c r true hr (fun N => (hinf N).2)
  refine ⟨u, v, hu_inj, hv_inj, ?_, ?_, ?_⟩
  · intro x
    rw [hu_range x, hv_range x]
    cases c x <;> simp
  · exact OMA.R_Erdos197_erdos_197_R1_H2_R1.no_3ap_of_rank c r u false hu_inj
      (fun i => (hu_range (u i)).mp ⟨i, rfl⟩) hu_mono havoid
  · exact OMA.R_Erdos197_erdos_197_R1_H2_R1.no_3ap_of_rank c r v true hv_inj
      (fun i => (hv_range (v i)).mp ⟨i, rfl⟩) hv_mono havoid
