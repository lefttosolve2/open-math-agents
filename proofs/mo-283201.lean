import OMAStatements.S_mo_283201
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_283201.main := by
  intro p m n u₁ v₁ u₂ v₂ s₂ s₁ s₀ hp hdisc hlat hform
  let P : ℤ := p
  have hm : ¬ P ∣ m := by
    intro h
    apply hdisc
    exact dvd_sub (by simpa only [pow_two] using dvd_mul_of_dvd_left h m) ⟨4*n, by ring⟩
  have hgcd : Int.gcd m P = 1 := by
    have h := Int.natCast_dvd_natCast.mp (show (Int.gcd m P : ℤ) ∣ (p : ℤ) from Int.gcd_dvd_right m P)
    rcases (Nat.dvd_prime hp).mp h with h | h
    · exact h
    · exact (hm (by simpa only [h] using Int.gcd_dvd_left m P)).elim
  let r : ℤ := -n * Int.gcdA m P
  have hr : P ∣ m*r + n := by
    refine ⟨n*Int.gcdB m P, ?_⟩
    have h := Int.gcd_eq_gcd_ab m P
    rw [hgcd, Nat.cast_one] at h
    dsimp only [r]
    linear_combination n * h
  let D := u₁*v₂-u₂*v₁
  have h₁ : P ∣ m*u₁+n*v₁ := (hlat _ _).mpr ⟨1,0,by ring,by ring⟩
  have h₂ : P ∣ m*u₂+n*v₂ := (hlat _ _).mpr ⟨0,1,by ring,by ring⟩
  have hdet₁ : P ∣ D := by
    have he : m*D = (m*u₁+n*v₁)*v₂ - (m*u₂+n*v₂)*v₁ := by dsimp [D]; ring
    have hd : P ∣ m * D := he ▸ dvd_sub (dvd_mul_of_dvd_left h₁ v₂) (dvd_mul_of_dvd_left h₂ v₁)
    exact ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hd).resolve_left hm
  have hdet₂ : D ∣ P := by
    obtain ⟨a,b,hx,hy⟩ := (hlat P 0).mp ⟨m,by ring⟩
    obtain ⟨c,d,hx',hy'⟩ := (hlat r 1).mp (by simpa using hr)
    refine ⟨a*d-b*c, ?_⟩
    calc
      P = P*1-r*0 := by ring
      _ = (a*u₁+b*u₂)*(c*v₁+d*v₂) - (c*u₁+d*u₂)*(a*v₁+b*v₂) := by
        rw [← hx, ← hy, ← hx', ← hy']
      _ = D * (a*d-b*c) := by dsimp only [D]; ring
  have hD : D^2 = P^2 := by
    have hn : D.natAbs = P.natAbs := Nat.dvd_antisymm
      (Int.natAbs_dvd_natAbs.mpr hdet₂) (Int.natAbs_dvd_natAbs.mpr hdet₁)
    exact Int.natAbs_eq_iff_sq_eq.mp hn
  let A := P*u₁^2 + m*u₁*v₁+n*v₁^2
  let C := P*u₂^2 + m*u₂*v₂+n*v₂^2
  let B := 2*P*u₁*u₂ + m*(u₁*v₂+u₂*v₁) + 2*n*v₁*v₂
  have hA : A = P*s₂ := by simpa [A] using hform 1 0
  have hC : C = P*s₀ := by simpa [C] using hform 0 1
  have hB : B = P*s₁ := by
    dsimp only [A,B,C] at hA hC ⊢
    linear_combination (hform 1 1) - hA - hC
  have he : B^2 - 4*A*C = D^2*(m^2-4*P*n) := by
    dsimp [A,B,C,D]
    ring
  rw [hA,hB,hC,hD] at he
  have hP : P ≠ 0 := by
    change (p : ℤ) ≠ 0
    exact_mod_cast hp.ne_zero
  apply mul_left_cancel₀ (pow_ne_zero 2 hP)
  linear_combination he
