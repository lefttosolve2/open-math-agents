import OMAStatements.S_mo_267977
import Mathlib

open OMA.S_mo_267977

theorem S8_sub {H : Type*} [Monoid H] (Q : Set H) (hQ : PrimeIdeal H Q) : Q ⊆ OMA.S_mo_267977.nonunits H := by
  intro x hx hu
  apply hQ.1
  ext y
  simp only [Set.mem_univ, iff_true]
  obtain ⟨u, rfl⟩ := hu
  have := hQ.2.1 _ hx (↑u⁻¹ * y)
  rwa [← mul_assoc, Units.mul_inv, one_mul] at this

theorem S8_pow {H : Type*} [Monoid H] (Q : Set H) (hQ : PrimeIdeal H Q) (x : H) :
    ∀ m : ℕ, x ^ m ∈ Q → x ∈ Q := by
  intro m
  induction m with
  | zero =>
    intro h
    exfalso
    apply hQ.1
    ext y
    simp only [Set.mem_univ, iff_true]
    have := hQ.2.1 _ h y
    rwa [pow_zero, one_mul] at this
  | succ m ih =>
    intro h
    rw [pow_succ] at h
    rcases hQ.2.2 _ _ h with h' | h'
    · exact ih h'
    · exact h'

theorem S8_sup {H : Type*} [Monoid H] (k : ℕ) (Q : Set H) (hQ : PrimeIdeal H Q)
    (h : nonunitsPower H k ⊆ Q) : OMA.S_mo_267977.nonunits H ⊆ Q := by
  intro x hx
  apply S8_pow Q hQ x k
  apply h
  exact ⟨fun _ => x, fun _ => hx, by simp⟩

theorem OMA.solution : type_of% @OMA.S_mo_267977.main := by
  intro H _ k _
  unfold mu
  apply csSup_le
  · exact ⟨0, ⟨fun _ => nonunitsPower H k, rfl, fun i => i.elim0⟩⟩
  rintro n ⟨P, h0, hP⟩
  by_contra hn'
  have hn : 2 ≤ n := by omega
  obtain ⟨hp1, hs1⟩ := hP ⟨0, by omega⟩
  obtain ⟨hp2, hs2⟩ := hP ⟨1, by omega⟩
  have e0 : Fin.castSucc (⟨0, by omega⟩ : Fin n) = 0 := rfl
  have e1 : Fin.castSucc (⟨1, by omega⟩ : Fin n) = Fin.succ (⟨0, by omega⟩ : Fin n) := rfl
  rw [e0, h0] at hs1
  rw [e1] at hs2
  have a1 := S8_sup k _ hp1 hs1.subset
  have a2 := S8_sub _ hp2
  exact hs2.2 (a2.trans a1)
