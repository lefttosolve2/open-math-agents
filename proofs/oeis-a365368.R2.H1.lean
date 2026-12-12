import OMAReductions.R_oeis_a365368_R2

/-!
The rounding error is determined by the residue modulo 3. Thus if
two words coincide, multiplying the difference after k steps by 3^k
gives 5^k times the original difference. Cancel 5^k and compare sizes.
-/

open Function

namespace TernaryOrbit

private def T (x : ℕ) : ℕ := (5*x+1)/3

private theorem subtract (x y k : ℕ)
    (h : ∀ i < k, T^[i] x % 3 = T^[i] y % 3) :
    (3:ℤ)^k * ((T^[k] x:ℤ) - (T^[k] y:ℤ)) = 5^k * ((x:ℤ) - y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have diff (a b : ℕ) (hm : a%3=b%3) :
        (3:ℤ)*((T a:ℤ) - T b) = 5*((a:ℤ) - b) := by unfold T;omega
    rw [iterate_succ_apply',iterate_succ_apply' T k y,pow_succ,mul_assoc,
      diff _ _ (h k (by omega)),pow_succ]
    have hi := ih (fun i hi => h i (by omega))
    linear_combination 5*hi

end TernaryOrbit

open TernaryOrbit

theorem OMA.solution : OMA.R_oeis_a365368_R2.H1 := by
  intro k
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,by simp⟩
  intro x y h
  have hsame (i : ℕ) (hi : i < k) : T^[i] x.val % 3 = T^[i] y.val % 3 :=
    congrArg Fin.val (congrFun h ⟨i,hi⟩)
  have cp : IsCoprime ((3:ℤ)^k) (5^k) :=
    (show IsCoprime (3:ℤ) 5 from ⟨2,-1,by norm_num⟩).pow
  have dvd : (3:ℤ)^k ∣ ((x.val:ℤ) - y.val) :=
    cp.dvd_of_dvd_mul_left ⟨_,(subtract _ _ _ hsame).symm⟩
  have hx : (x.val:ℤ) < 3^k := by exact_mod_cast x.isLt
  have hy : (y.val:ℤ) < 3^k := by exact_mod_cast y.isLt
  have eq := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd (by omega)
  exact Fin.ext (by omega)
