import OMAStatements.S_oeis_a375775
import Mathlib

namespace OMA.A375775proof
open OMA.S_oeis_a375775

theorem thm : type_of% @OMA.S_oeis_a375775.main := by
  intro hD K
  let c : Fin (K+2) → ℤ := fun j => if j.val = 0 then 2 else ((j.val : ℤ) - 1) * j.val
  have hadm : ∀ q : ℕ, q.Prime → ∃ x : ℤ, ∀ i, ¬ (q : ℤ) ∣ (fun _ => (1:ℤ)) i * x + c i := by
    intro q hq
    haveI := Fact.mk hq
    let f : ZMod q → ZMod q := fun i => i * (i + 1)
    have hni : ¬ Function.Injective f := by
      intro hinj
      have h0 : (0 : ZMod q) = -1 := hinj (by simp [f])
      have h1 : (1 : ZMod q) = 0 := by linear_combination h0
      exact one_ne_zero h1
    have hns : ¬ Function.Surjective f := fun hs => hni (Finite.injective_iff_surjective.2 hs)
    simp only [Function.Surjective, not_forall, not_exists] at hns
    obtain ⟨r, hr⟩ := hns
    obtain ⟨y, hy⟩ := ZMod.intCast_surjective (-r : ZMod q)
    refine ⟨y, fun j hdvd => ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdvd
    simp only [c] at hdvd
    split_ifs at hdvd with hj
    · apply hr 1
      push_cast at hdvd
      rw [hy] at hdvd
      simp only [f]
      linear_combination hdvd
    · apply hr ((j.val : ZMod q) - 1)
      push_cast at hdvd
      rw [hy] at hdvd
      simp only [f]
      linear_combination hdvd
  obtain ⟨x, -, hx⟩ := hD (K+2) (fun _ => 1) c (by omega) (fun _ => one_pos) hadm 0
  refine ⟨x, ?_, ?_, ?_⟩
  · have h := hx ⟨1, by omega⟩
    simp only [c, show (1 : ℕ) ≠ 0 by omega, if_false] at h
    have e : (1 : ℤ) * (x : ℤ) + (((1 : ℕ) : ℤ) - 1) * ((1 : ℕ) : ℤ) = ((x : ℕ) : ℤ) := by
      push_cast; ring
    rw [e, Int.toNat_natCast] at h
    exact h
  · have h := hx ⟨0, by omega⟩
    simp only [c, if_true] at h
    have e : (1 : ℤ) * (x : ℤ) + 2 = ((x + 2 : ℕ) : ℤ) := by push_cast; ring
    rw [e, Int.toNat_natCast] at h
    exact h
  · intro i hi1 hiK
    have h := hx ⟨i + 1, by omega⟩
    simp only [c, show i + 1 ≠ 0 by omega, if_false] at h
    have e : (1 : ℤ) * (x : ℤ) + (((i + 1 : ℕ) : ℤ) - 1) * ((i + 1 : ℕ) : ℤ) =
        ((x + i * (i + 1) : ℕ) : ℤ) := by push_cast; ring
    rw [e, Int.toNat_natCast] at h
    exact h

end OMA.A375775proof

theorem OMA.solution : type_of% @OMA.S_oeis_a375775.main := OMA.A375775proof.thm
