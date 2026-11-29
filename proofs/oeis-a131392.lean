import OMAStatements.S_oeis_a131392
import Mathlib

/-!
Proof of the implication stated in OEIS A131392.

Every value d(k+1), k >= 1, produced by Rule 1 is nonzero: it is a negative Step 1 value or
a positive Step 2 value. So the positions m+1 >= 2 split into those with d(m+1) > 0 and
those with d(m+1) < 0. If every integer occurs in A131389, both kinds of position occur
infinitely often (distinct positive, resp. negative, values sit at distinct positions), so
A131391 and A131392 enumerate these two sets completely, and they are complementary in
the positive integers.
-/

namespace OMA.A131392Proof

open OMA.S_oeis_a131392

theorem step_ne (A D : List ℤ) (a : ℤ) : step A D a ≠ 0 := by
  unfold step
  split
  · rename_i h t heq
    have hm : h ∈ ((List.range a.toNat).map (fun j : ℕ => -((j : ℤ) + 1))).filter
        (fun h => decide (1 - a < h) && !(D.contains h) && !(A.contains (a + h))) := by
      rw [heq]; exact List.mem_cons_self
    rw [List.mem_filter, List.mem_map] at hm
    obtain ⟨⟨j, _, rfl⟩, _⟩ := hm
    omega
  · split
    · rename_i _ h t heq
      have hm : h ∈ ((List.range (A.length + D.length + 1)).map (fun j : ℕ => (j : ℤ) + 1)).filter
          (fun h => !(D.contains h) && !(A.contains (a + h))) := by
        rw [heq]; exact List.mem_cons_self
      rw [List.mem_filter, List.mem_map] at hm
      obtain ⟨⟨j, _, rfl⟩, _⟩ := hm
      omega
    · norm_num

theorem d_ne (j : ℕ) : d (j + 2) ≠ 0 := by
  simp only [d, show j + 2 - 1 = j + 1 by omega, run, List.headD_cons]
  exact step_ne _ _ _

theorem d_one : d 1 = 0 := by
  simp [d, run]

/-- A set of positions containing a position for each value of an injective family is infinite. -/
theorem infinite_of (hyp : ∀ z : ℤ, ∃! n : ℕ, 1 ≤ n ∧ d n = z) (g : ℕ → ℤ)
    (hg : Function.Injective g) (hg0 : ∀ z, g z ≠ 0) (p : ℕ → Prop)
    (hp : ∀ m, (∃ z, d (m + 1) = g z) → p m) : (setOf p).Infinite := by
  let f : ℕ → ℕ := fun z => (hyp (g z)).exists.choose - 1
  have hf1 : ∀ z, 2 ≤ (hyp (g z)).exists.choose := by
    intro z
    obtain ⟨h1, h2⟩ := (hyp (g z)).exists.choose_spec
    rcases Nat.lt_or_ge (hyp (g z)).exists.choose 2 with h | h
    · have : (hyp (g z)).exists.choose = 1 := by omega
      rw [this, d_one] at h2
      exact absurd h2.symm (hg0 z)
    · exact h
  have hfd : ∀ z, d (f z + 1) = g z := by
    intro z
    have := (hyp (g z)).exists.choose_spec.2
    simp only [f]
    rwa [Nat.sub_add_cancel (by have := hf1 z; omega)]
  apply Set.infinite_of_injective_forall_mem (f := f)
  · intro z1 z2 h
    apply hg
    rw [← hfd z1, ← hfd z2, h]
  · intro z
    exact hp _ ⟨z, hfd z⟩

theorem range_iff (p : ℕ → Prop) (hinf : (setOf p).Infinite) (m : ℕ) :
    (∃ n : ℕ, 1 ≤ n ∧ Nat.nth p (n - 1) = m) ↔ p m := by
  have hr := Nat.range_nth_of_infinite hinf
  constructor
  · rintro ⟨n, _, hn⟩
    have : m ∈ Set.range (Nat.nth p) := ⟨n - 1, hn⟩
    rw [hr] at this
    exact this
  · intro h
    have : m ∈ Set.range (Nat.nth p) := by rw [hr]; exact h
    obtain ⟨n, hn⟩ := this
    exact ⟨n + 1, by omega, by simpa using hn⟩

end OMA.A131392Proof

open OMA.A131392Proof OMA.S_oeis_a131392 in
theorem OMA.solution : type_of% @OMA.S_oeis_a131392.main := by
  intro hyp m hm
  have hpos : (setOf (fun m : ℕ => 0 < d (m + 1))).Infinite :=
    infinite_of hyp (fun z => (z : ℤ) + 1) (fun a b h => by simpa using h) (fun z => by omega) _
      (fun m ⟨z, hz⟩ => by rw [hz]; omega)
  have hneg : (setOf (fun m : ℕ => d (m + 1) < 0)).Infinite :=
    infinite_of hyp (fun z => -((z : ℤ) + 1)) (fun a b h => by simpa using h) (fun z => by omega) _
      (fun m ⟨z, hz⟩ => by rw [hz]; omega)
  unfold A131391 A131392
  rw [range_iff _ hneg, range_iff _ hpos]
  have := d_ne (m - 1)
  rw [show m - 1 + 2 = m + 1 by omega] at this
  omega
