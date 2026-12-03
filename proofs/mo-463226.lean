import OMAStatements.S_mo_463226
import Mathlib

namespace OMA.X_mo_463226

open OMA.S_mo_463226

variable {G A : Type} [Group G] [CommGroup A]

def shear (f : G →* A) : MulAut (G × A) where
  toFun x := (x.1, x.2 * f x.1)
  invFun x := (x.1, x.2 * (f x.1)⁻¹)
  left_inv x := by simp [mul_assoc]
  right_inv x := by simp [mul_assoc]
  map_mul' x y := by simp [mul_mul_mul_comm]

lemma shear_pow (f : G →* A) (x : G × A) (m : ℕ) :
    (shear f ^ m) x = (x.1, x.2 * (f x.1) ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', MulAut.mul_apply, ih]
    simp [shear, pow_succ, mul_assoc]

lemma inner_mem_range {H : Type} [Group H] {α : MulAut H} (h : α ∈ Inn H) :
    α ∈ (MulAut.conj : H →* MulAut H).range := by
  let N := (MulAut.conj : H →* MulAut H).range
  haveI : N.Normal := ⟨by
    rintro _ ⟨x, rfl⟩ y
    refine ⟨y x, ?_⟩
    ext z
    simp [MulAut.mul_apply, mul_assoc]⟩
  exact Subgroup.normalClosure_le_normal (N := N) Set.Subset.rfl h

lemma inner_apply_snd {α : MulAut (G × A)} (h : α ∈ Inn (G × A)) (x : G × A) :
    (α x).2 = x.2 := by
  obtain ⟨y, rfl⟩ := inner_mem_range h
  simp [Prod.mul_def, mul_comm, mul_left_comm]

lemma power_outside (f : G →* A) (g : G) (h : ∀ m : ℕ, 0 < m → f g ^ m ≠ 1)
    (m : ℕ) (hm : 0 < m) :
    (QuotientGroup.mk' (Inn (G × A)) (shear f)) ^ m ∉ outProd G A := by
  intro hh
  rw [← map_pow] at hh
  obtain ⟨β, ⟨p, rfl⟩, he⟩ := Subgroup.mem_map.mp hh
  obtain ⟨z, hz, he'⟩ := (QuotientGroup.mk'_eq_mk' _).mp he
  have hz' := inner_apply_snd hz (g, 1)
  have he'' := congrArg (fun α : MulAut (G × A) => (α (g, 1)).2) he'
  change p.2 ((z (g, 1)).2) = ((shear f ^ m) (g, 1)).2 at he''
  rw [hz', map_one] at he''
  exact h m hm (by simpa only [shear_pow, one_mul] using he''.symm)

end OMA.X_mo_463226

open OMA.S_mo_463226 OMA.X_mo_463226

theorem OMA.solution : type_of% @OMA.S_mo_463226.main := by
  intro k a hk ha hf
  let G := FreeGroup (Fin k)
  let A := Multiplicative (Fin a → ℤ)
  let f : G →* A := FreeGroup.lift fun _ => Multiplicative.ofAdd (fun _ => (1 : ℤ))
  let g : G := FreeGroup.of ⟨0, by omega⟩
  have hinf (m : ℕ) (hm : 0 < m) : f g ^ m ≠ 1 := by
    intro h
    let i : Fin a := ⟨0, by omega⟩
    have h' := congrArg (fun v : A => v.toAdd i) h
    have hf : f g = Multiplicative.ofAdd (fun _ : Fin a => (1 : ℤ)) := FreeGroup.lift_apply_of
    change (f g ^ m).toAdd i = (0 : ℤ) at h'
    rw [hf, toAdd_pow] at h'
    have h'' : (m : ℤ) = 0 := by
      change m • (1 : ℤ) = 0 at h'
      simpa [nsmul_eq_mul] using h'
    omega
  obtain ⟨m, hm, _, hpow⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    hf.index_ne_zero (QuotientGroup.mk' (Inn (G × A)) (shear f))
  exact power_outside f g hinf m hm hpow
