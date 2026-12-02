import OMAStatements.S_mo_309781
import Mathlib

namespace OMA.X_mo_309781

private theorem aut_square (e : MulAut (Multiplicative ℤ)) : e ^ 2 = 1 := by
  let f : ℤ ≃+ ℤ := e.toAdditive
  have hf (x : ℤ) : f x = x * f 1 := by
    have h := map_zsmul f x (1 : ℤ)
    change f (x * 1) = x * f 1 at h
    simpa using h
  obtain ⟨y,hy⟩ := f.surjective 1
  have hu : IsUnit (f 1) := isUnit_iff_dvd_one.2 ⟨y,by simpa [hf y,mul_comm] using hy.symm⟩
  have hf' : f 1 = 1 ∨ f 1 = -1 := Int.isUnit_iff.mp hu
  ext x
  change f (f x.toAdd) = x.toAdd
  rw [hf (f x.toAdd), hf x.toAdd]
  rcases hf' with he|he <;> rw [he] <;> ring

theorem result : type_of% @OMA.S_mo_309781.main := by
  intro N hN φ
  apply MonoidHom.ext
  intro x
  change φ x = 1
  have hx : x ^ N = 1 := by
    change N • x.toAdd = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hφN : φ x ^ N = 1 := by rw [← map_pow,hx,map_one]
  have hd : orderOf (φ x) ∣ Nat.gcd N 2 :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hφN) (orderOf_dvd_of_pow_eq_one (aut_square (φ x)))
  rw [show N.gcd 2 = 1 from Nat.coprime_two_right.2 hN] at hd
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd)

end OMA.X_mo_309781

theorem OMA.solution : type_of% @OMA.S_mo_309781.main := OMA.X_mo_309781.result
