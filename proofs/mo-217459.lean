import OMAStatements.S_mo_217459

open OMA.S_mo_217459

theorem OMA.solution : type_of% @OMA.S_mo_217459.main := by
  intro n d hn hd
  let a : Fin (n - 2) → ℤ := fun i => d i
  let s := ∑ i, a i
  let D := ∏ i, a i
  let h := ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i ≤ j), a i * a j
  let q := ∑ i, a i ^ 2
  have ha (i : Fin (n - 2)) : 1 ≤ a i := by
    change 1 ≤ (d i : ℤ)
    exact_mod_cast hd i
  have hD : 0 < D := Finset.prod_pos (fun i _ => by linarith [ha i])
  have hs : s ^ 2 = ∑ i, ∑ j, a i * a j := by
    simp only [s, pow_two, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  have hh : h = ∑ i, ∑ j, if i ≤ j then a i * a j else 0 := by
    simp only [h, Finset.sum_filter]
  have hswap : h = ∑ i, ∑ j, if j ≤ i then a i * a j else 0 := by
    rw [hh, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm (a j) (a i)]
  have hdiag : (∑ i, ∑ j, if i = j then a i * a j else 0) = q := by
    simp [q, pow_two]
  have htri : h + h = s ^ 2 + q := by
    calc
      h + h = (∑ i, ∑ j, if i ≤ j then a i * a j else 0) +
          (∑ i, ∑ j, if j ≤ i then a i * a j else 0) := congrArg₂ (· + ·) hh hswap
      _ = s ^ 2 + q := by
        rw [hs, ← hdiag, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rcases lt_trichotomy i j with hij | rfl | hij
        · simp [hij.le, not_le.mpr hij, hij.ne]
        · simp
        · simp [hij.le, not_le.mpr hij, hij.ne.symm]
  have hc_nat : (n + 1) * n = (n + 1).choose 2 * 2 := by
    simpa using Nat.add_one_mul_choose_eq n 1
  have hc : ((n : ℤ) + 1) * n = ((n + 1).choose 2 : ℤ) * 2 := by
    exact_mod_cast hc_nat
  have he : c1sq n d - 2 * c2 n d = ((n : ℤ) + 1 - q) * D := by
    change (((n : ℤ) + 1 - s)^2 * D -
      2 * ((((n + 1).choose 2 : ℤ) - ((n : ℤ) + 1) * s + h) * D)) = _
    linear_combination (hc - htri) * D
  refine ⟨he, ?_⟩
  have hsign : 2 * c2 n d < c1sq n d ↔ 0 < (n : ℤ) + 1 - q := by
    rw [← sub_pos, he]
    exact (mul_pos_iff_of_pos_right hD)
  rw [hsign]
  have hcard : (∑ _ : Fin (n - 2), (1 : ℤ)) = (n : ℤ) - 2 := by
    simp [Int.ofNat_sub hn]
  have hdiff : (∑ i, (a i ^ 2 - 1)) = q - ((n : ℤ) - 2) := by
    rw [Finset.sum_sub_distrib, hcard]
  have hnn (i : Fin (n - 2)) : 0 ≤ a i ^ 2 - 1 := by
    nlinarith [ha i]
  constructor
  · intro hp i
    by_contra hi
    have hdi := hd i
    have hb : 2 ≤ a i := by
      change 2 ≤ (d i : ℤ)
      exact_mod_cast (show 2 ≤ d i by omega)
    have hbig : 3 ≤ a i ^ 2 - 1 := by nlinarith
    have hsingle : a i ^ 2 - 1 ≤ ∑ j, (a j ^ 2 - 1) :=
      Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
    rw [hdiff] at hsingle
    linarith
  · intro hall
    have hq : q = (n : ℤ) - 2 := by
      simpa [q, a, hall] using hcard
    rw [hq]
    linarith
