import ProfileCertificate
import Mathlib.Data.Fin.Tuple.Sort

namespace TriLower

private theorem index_moments (n : ℕ) :
    2 * (∑ i : Fin n, (i.val : ℤ)) = n * ((n : ℤ) - 1) ∧
    6 * (∑ i : Fin n, (i.val : ℤ)^2) = n * ((n : ℤ) - 1) * (2*n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, Nat.cast_succ]
    constructor <;> nlinarith [ih.1, ih.2]

private theorem pair_variance {n : ℕ} (w : Fin n → ℤ) :
    (∑ i, ∑ j, (w i - w j)^2) =
      2 * ((n : ℤ) * (∑ i, (w i)^2) - (∑ i, w i)^2) := by
  simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  simp only [← Finset.mul_sum]
  ring

private theorem gap_monotone {n : ℕ} {w : Fin n → ℤ} (h : StrictMono w) :
    Monotone (fun i => w i - (i.val : ℤ)) := by
  cases n with
  | zero => exact fun i => Fin.elim0 i
  | succ n =>
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    have hlt := h (Fin.castSucc_lt_succ (i := i))
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_succ]
    omega

private theorem gap_square {n : ℕ} {w : Fin n → ℤ} (h : StrictMono w) (i j : Fin n) :
    ((i.val : ℤ) - j.val)^2 ≤ (w i - w j)^2 := by
  have hl {k l : Fin n} (hk : l ≤ k) : ((k.val : ℤ) - l.val)^2 ≤ (w k - w l)^2 := by
    have hh := gap_monotone h hk
    change w l - (l.val : ℤ) ≤ w k - k.val at hh
    have hj : (l.val : ℤ) ≤ k.val := by exact_mod_cast hk
    exact pow_le_pow_left₀ (by omega) (by omega) 2
  rcases le_total j i with c | c
  · exact hl c
  · calc
      _ = ((j.val : ℤ) - i.val)^2 := by ring
      _ ≤ (w j - w i)^2 := hl c
      _ = _ := by ring

/-- The variance of distinct integers is at least that of consecutive integers. -/
theorem integer_width_variance {n : ℕ} (w : Fin n → ℤ) (hinj : Function.Injective w) :
    (n : ℤ)^2 * (n^2-1) ≤ 12 * (n * (∑ i, (w i)^2) - (∑ i, w i)^2) := by
  let σ := Tuple.sort w
  let v := w ∘ σ
  have mono : StrictMono v := (Tuple.monotone_sort w).strictMono_of_injective (hinj.comp σ.injective)
  have hs : ∑ i, v i = ∑ i, w i := Equiv.sum_comp σ w
  have hq : ∑ i, (v i)^2 = ∑ i, (w i)^2 := Equiv.sum_comp σ (fun i => (w i)^2)
  have hindex : 6 * (∑ i : Fin n, ∑ j : Fin n, ((i.val : ℤ) - j.val)^2) =
      (n : ℤ)^2 * (n^2-1) := by
    calc
      _ = 2*n*(6*(∑ i : Fin n, (i.val : ℤ)^2)) -
          3*(2*(∑ i : Fin n, (i.val : ℤ)))^2 := by
        rw [pair_variance (fun i : Fin n => (i.val : ℤ))]
        ring
      _ = _ := by rw [(index_moments n).1, (index_moments n).2]; ring
  rw [← hindex, ← hs, ← hq]
  calc
    _ ≤ 6 * (∑ i, ∑ j, (v i - v j)^2) := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ =>
        Finset.sum_le_sum (fun j _ => gap_square mono i j))) (by decide)
    _ = _ := by rw [pair_variance]; ring

/-- The signed sum and area identities give a scale bound for any integral width profile. -/
theorem integer_width_scale_bound {n : ℕ} (hn : 2 ≤ n) (w : Fin n → ℤ)
    (hinj : Function.Injective w) (D : ℤ)
    (hs : ∑ i, w i = D) (ha : ∑ i, (w i)^2 = D^2) :
    (n : ℤ)^2 * (n+1) ≤ 12*D^2 := by
  have h := integer_width_variance w hinj
  rw [hs, ha] at h
  have hpos : 0 < (n : ℤ)-1 := by omega
  apply le_of_mul_le_mul_left (a := (n : ℤ)-1) _ hpos
  calc
    ((n : ℤ)-1)*(n^2*(n+1)) = n^2*(n^2-1) := by ring
    _ ≤ _ := h
    _ = _ := by ring

/-- At fifteen tiles, the positive integral scale must be at least 18. -/
theorem fifteen_width_scale {D : ℕ} (w : Fin 15 → ℤ) (hinj : Function.Injective w)
    (hs : ∑ i, w i = D) (ha : ∑ i, (w i)^2 = (D : ℤ)^2) : 18 ≤ D := by
  have h := integer_width_scale_bound (by decide : 2 ≤ 15) w hinj D hs ha
  by_contra! hsmall
  have hD : (D : ℤ) ≤ 17 := by omega
  have hsq := pow_le_pow_left₀ (Int.natCast_nonneg D) hD 2
  norm_num at h hsq
  omega

/-- When physical side lengths are integers, the outer side is an integer and
the signed integer widths satisfy both exact moment identities. -/
theorem PartitionProfile.integer_scale_moments {n : ℕ} (P : PartitionProfile n)
    {L : ℝ} (hL : 0 < L) (s : Fin n → ℕ) (hside : ∀ i, |P.p i| * L = s i) :
    ∃ (D : ℕ) (w : Fin n → ℤ), (D : ℝ) = L ∧ Function.Injective w ∧
      (∀ i, w i ≠ 0) ∧ (∑ i, w i) = D ∧ (∑ i, (w i)^2) = (D : ℤ)^2 := by
  classical
  let w : Fin n → ℤ := fun i => if 0 ≤ P.p i then (s i : ℤ) else -(s i : ℤ)
  have hw (i : Fin n) : (w i : ℝ) = P.p i * L := by
    have hi := hside i
    by_cases h : 0 ≤ P.p i
    · rw [abs_of_nonneg h] at hi
      simpa [w, h] using hi.symm
    · rw [abs_of_neg (lt_of_not_ge h), neg_mul] at hi
      simp only [w, if_neg h, Int.cast_neg, Int.cast_natCast]
      linarith
  have hwpos (i : Fin n) : w i ≠ 0 := by
    intro hi
    have h := hw i
    rw [hi, Int.cast_zero] at h
    exact (mul_ne_zero (P.nonzero i) hL.ne') h.symm
  have hwi : Function.Injective w := by
    intro i j hij
    apply P.distinct
    exact mul_right_cancel₀ hL.ne' ((hw i).symm.trans (by rw [hij, hw j]))
  have hSum : ((∑ i, w i : ℤ) : ℝ) = L := by
    push_cast
    simp_rw [hw]
    rw [← Finset.sum_mul, P.total_signed, one_mul]
  have hnonneg : (0 : ℤ) ≤ ∑ i, w i := by exact_mod_cast (hSum.symm ▸ hL.le)
  let D := (∑ i, w i).toNat
  have hD : (D : ℤ) = ∑ i, w i := Int.toNat_of_nonneg hnonneg
  have hDL : (D : ℝ) = L := by exact_mod_cast (congrArg (fun z : ℤ => (z : ℝ)) hD).trans hSum
  refine ⟨D,w,hDL,hwi,hwpos,hD.symm,?_⟩
  have hArea : (∑ i, (w i : ℝ)^2) = (D : ℝ)^2 := by
    simp_rw [hw, mul_pow]
    rw [← Finset.sum_mul, P.area, one_mul, hDL]
  exact_mod_cast hArea

/-- Every physical integral-side realization obeys the general scale bound. -/
theorem PartitionProfile.integer_scale_bound {n : ℕ} (hn : 2 ≤ n) (P : PartitionProfile n)
    {L : ℝ} (hL : 0 < L) (s : Fin n → ℕ) (hside : ∀ i, |P.p i| * L = s i) :
    ∃ D : ℕ, (D : ℝ) = L ∧ n^2*(n+1) ≤ 12*D^2 := by
  obtain ⟨D,w,hDL,hinj,_,hs,ha⟩ := P.integer_scale_moments hL s hside
  exact ⟨D,hDL,by exact_mod_cast integer_width_scale_bound hn w hinj D hs ha⟩

end TriLower
