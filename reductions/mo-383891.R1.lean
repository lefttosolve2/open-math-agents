import OMAStatements.S_mo_383891

namespace OMA.R_mo_383891_R1

-- A fixed difference d between the two anchors gives the factorization
-- d = (w - u) * (w + u) for each pair of roots u and w from a new vertex.
private theorem clique_of_factors {m a d s : ℕ} {T : Finset ℕ}
    (ha : 0 < a) (hd : 0 < d) (hs : 2 * a + d = s * s) (hcard : T.card = m)
    (large : ∀ u ∈ T, 2 * a + d < u * u)
    (factors : ∀ u ∈ T, ∃ v : ℕ, d = v * (v + 2 * u))
    (pairs : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → IsSquare (u * u + v * v - 2 * a)) :
    ∃ S : Finset ℕ, S.card = m + 2 ∧ (∀ x ∈ S, 0 < x) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → IsSquare (x + y) := by
  let f (u : ℕ) := u * u - a
  let U := T.image f
  have Ularge {x : ℕ} (hx : x ∈ U) : a + d < x := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    have h := large u hu
    dsimp [f]
    omega
  have square_inj : Set.InjOn f (T : Set ℕ) := by
    intro u hu v hv eq
    have h₁ := large u hu
    have h₂ := large v hv
    change u * u - a = v * v - a at eq
    have h : u * u = v * v := by omega
    rcases lt_trichotomy u v with hlt | heq | hlt
    · exact False.elim ((ne_of_lt (Nat.mul_lt_mul_of_lt_of_le hlt (Nat.le_of_lt hlt) (by omega))) h)
    · exact heq
    · exact False.elim ((ne_of_lt (Nat.mul_lt_mul_of_lt_of_le hlt (Nat.le_of_lt hlt) (by omega))) h.symm)
  have apart {u v : ℕ} (hu : u ∈ T) (hv : v ∈ T) (hne : f u ≠ f v) :
      IsSquare (f u + f v) := by
    have hu' := large u hu
    have hv' := large v hv
    have eq : f u + f v = u * u + v * v - 2 * a := by
      dsimp [f]
      omega
    exact eq ▸ pairs u hu v hv (fun h => hne (congrArg f h))
  have first {x : ℕ} (hx : x ∈ U) : IsSquare (a + x) := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    have h := large u hu
    exact ⟨u, by dsimp [f]; omega⟩
  have second {x : ℕ} (hx : x ∈ U) : IsSquare (a + d + x) := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv⟩ := factors u hu
    have h := large u hu
    refine ⟨u + v, ?_⟩
    have eq : a + d + f u = u * u + d := by dsimp [f]; omega
    rw [eq, hv]
    ring
  have ab : IsSquare (a + (a + d)) := ⟨s, by omega⟩
  have hbU : a + d ∉ U := fun hm => (lt_irrefl _ (Ularge hm))
  have haU : a ∉ U := fun hm => by have h := Ularge hm; omega
  have habU : a ∉ insert (a + d) U := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨by omega, haU⟩
  refine ⟨insert a (insert (a + d) U), ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem habU, Finset.card_insert_of_notMem hbU]
    change (T.image f).card + 1 + 1 = m + 2
    rw [Finset.card_image_of_injOn square_inj, hcard]
  · intro x hx
    simp only [Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hx
    · exact ha
    · omega
    · have h := Ularge hx
      omega
  · intro x hx y hy hne
    simp only [Finset.mem_insert] at hx hy
    rcases hx with rfl | rfl | hx <;> rcases hy with rfl | rfl | hy
    · exact (hne rfl).elim
    · exact ab
    · exact first hy
    · simpa only [Nat.add_comm] using ab
    · exact (hne rfl).elim
    · exact second hy
    · simpa only [Nat.add_comm] using first hx
    · simpa only [Nat.add_comm] using second hx
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      exact apart hu hv hne

/-- The first unresolved size amounts to four roots for a fixed difference. -/
def H1 : Prop :=
  ∃ (a d s : ℕ) (T : Finset ℕ), 0 < a ∧ 0 < d ∧ 2 * a + d = s * s ∧ T.card = 4 ∧
    (∀ u ∈ T, 2 * a + d < u * u ∧ ∃ v : ℕ, d = v * (v + 2 * u)) ∧
    ∀ u ∈ T, ∀ v ∈ T, u ≠ v → IsSquare (u * u + v * v - 2 * a)

/-- A one-step enlargement of the factorization construction. The anchors are
allowed to change, since a fixed difference has only finitely many divisors. -/
def H2 : Prop :=
  ∀ m : ℕ, 4 ≤ m →
    (∃ (a d s : ℕ) (T : Finset ℕ), 0 < a ∧ 0 < d ∧ 2 * a + d = s * s ∧ T.card = m ∧
      (∀ u ∈ T, 2 * a + d < u * u ∧ ∃ v : ℕ, d = v * (v + 2 * u)) ∧
      ∀ u ∈ T, ∀ v ∈ T, u ≠ v → IsSquare (u * u + v * v - 2 * a)) →
    ∃ (a d s : ℕ) (T : Finset ℕ), 0 < a ∧ 0 < d ∧ 2 * a + d = s * s ∧ T.card = m + 1 ∧
      (∀ u ∈ T, 2 * a + d < u * u ∧ ∃ v : ℕ, d = v * (v + 2 * u)) ∧
      ∀ u ∈ T, ∀ v ∈ T, u ≠ v → IsSquare (u * u + v * v - 2 * a)

theorem main : H1 → H2 → type_of% @OMA.S_mo_383891.main := by
  intro six many k
  by_cases small : k ≤ 5
  · -- MacLeod, On Sets of Integers where Each Pair Sums to a Square, Table 4.
    let W : Finset ℕ := {7442, 28658, 148583, 177458, 763442}
    have wcard : W.card = 5 := by decide
    have wpos : ∀ x ∈ W, 0 < x := by decide
    have wpairs : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → IsSquare (x + y) := by
      intro x hx y hy hne
      simp only [W, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact (hne rfl).elim
        | exact ⟨190, rfl⟩
        | exact ⟨395, rfl⟩
        | exact ⟨430, rfl⟩
        | exact ⟨878, rfl⟩
        | exact ⟨421, rfl⟩
        | exact ⟨454, rfl⟩
        | exact ⟨890, rfl⟩
        | exact ⟨571, rfl⟩
        | exact ⟨955, rfl⟩
        | exact ⟨970, rfl⟩
    obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq (show k ≤ W.card by omega)
    exact ⟨S, hcard, fun x hx => wpos x (hS hx),
      fun x hx y hy hne => wpairs x (hS hx) y (hS hy) hne⟩
  · have all : ∀ j : ℕ,
        ∃ (a d s : ℕ) (T : Finset ℕ), 0 < a ∧ 0 < d ∧ 2 * a + d = s * s ∧ T.card = 4 + j ∧
          (∀ u ∈ T, 2 * a + d < u * u ∧ ∃ v : ℕ, d = v * (v + 2 * u)) ∧
          ∀ u ∈ T, ∀ v ∈ T, u ≠ v → IsSquare (u * u + v * v - 2 * a) := by
      intro j
      induction j with
      | zero => exact six
      | succ j ih => exact many (4 + j) (by omega) ih
    obtain ⟨a, d, s, T, ha, hd, hs, hcard, hf, hp⟩ := all (k - 6)
    have hk : 4 + (k - 6) + 2 = k := by omega
    rw [← hk]
    exact clique_of_factors ha hd hs hcard (fun u hu => (hf u hu).1) (fun u hu => (hf u hu).2) hp

end OMA.R_mo_383891_R1
