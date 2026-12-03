import OMAStatements.S_mo_324534
import Mathlib

open Matrix Finset OMA.S_mo_324534

theorem OMA.solution : type_of% @OMA.S_mo_324534.main := by
  classical
  intro n w hw hwn hg
  have hn : 0 < n := by omega
  let g := Nat.gcd n w
  let z := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / g)
  have hz : IsPrimitiveRoot z g := Complex.isPrimitiveRoot_exp g (by omega)
  have hzn : z^n = 1 := (hz.pow_eq_one_iff_dvd _).mpr (Nat.gcd_dvd_left _ _)
  have hzw : z^w = 1 := (hz.pow_eq_one_iff_dvd _).mpr (Nat.gcd_dvd_right _ _)
  have hpmod (j : ℕ) : z ^ (j % n) = z^j := by
    calc
      _ = z ^ (j%n) * (z^n)^(j/n) := by simp [hzn]
      _ = _ := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  have hsum : (∑ j : Fin w, z ^ j.val) = 0 := by
    rw [Fin.sum_univ_eq_sum_range]
    have h := geom_sum_mul z w
    rw [hzw, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr (hz.ne_one hg))
  let b (i j : Fin n) := ∃ t < w, (i.val+t)%n = j.val
  let B : Matrix (Fin n) (Fin n) ℂ := (Int.castRingHom ℂ).mapMatrix (cyclicBand n w)
  let v (j : Fin n) := z^j.val
  let e (i : Fin n) (t : Fin w) : Fin n := ⟨(i.val+t.val)%n,Nat.mod_lt _ hn⟩
  have hei (i : Fin n) : Function.Injective (e i) := by
    intro a b he
    have hm : (i.val+a.val) ≡ (i.val+b.val) [MOD n] := congrArg Fin.val he
    exact Fin.ext ((Nat.ModEq.add_left_cancel' _ hm).eq_of_lt_of_lt
      (a.isLt.trans_le hwn) (b.isLt.trans_le hwn))
  have he (i : Fin n) : (univ.filter (b i)) = univ.image (e i) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨t, ht, ht'⟩
      exact ⟨⟨t,ht⟩,Fin.ext ht'⟩
    · rintro ⟨t,rfl⟩
      exact ⟨t.val,t.isLt,rfl⟩
  have hb (i j : Fin n) : B i j = if b i j then 1 else 0 := by
    by_cases h : b i j <;> simp [B, cyclicBand, b] at h ⊢ <;> simp [h]
  have hB : B *ᵥ v = 0 := by
    funext i
    change (∑ j, B i j * v j) = 0
    calc
      _ = ∑ j ∈ univ.filter (b i), v j := by
        rw [sum_filter]
        apply sum_congr rfl
        intro j _
        rw [hb]
        split <;> simp
      _ = _ := by
        rw [he, sum_image (fun _ _ _ _ h => hei i h)]
        simp only [v, e, hpmod, pow_add, ← mul_sum, hsum, mul_zero]
  let i₀ : Fin n := ⟨0,hn⟩
  have hv₀ : v i₀ = 1 := pow_zero z
  have hdet := det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hB
    (show v i₀ ∈ nonZeroDivisors ℂ by rw [hv₀]; exact one_mem _)
  change ((Int.castRingHom ℂ).mapMatrix (cyclicBand n w)).det = 0 at hdet
  rw [← RingHom.map_det] at hdet
  change ((cyclicBand n w).det : ℂ) = 0 at hdet
  exact_mod_cast hdet
