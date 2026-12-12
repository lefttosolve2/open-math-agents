import OMAStatements.S_mo_505998

namespace OMA.CongruentNumberProof

open OMA.S_mo_505998

private theorem modEq_iff_dvd_difference (a b m : ℤ) :
    (a ≡ b [ZMOD m]) ↔ m ∣ a - b := by
  exact ⟨fun h => h.symm.dvd, fun h => (Int.modEq_iff_dvd.mpr h).symm⟩

private theorem shifted (n x k d : ℤ) (p : ℕ) :
    Solves n x k (d + 3*x) p ↔
      Admissible n x ∧ p.Prime ∧
      (p : ℤ) ∣ cubicDefect n x k ∧ d ∣ quadraticDefect n x k ∧
      k*(p : ℤ) = primeNumerator n x d := by
  have eqn : (d + 3*x)^2 = k*(p : ℤ) + 4*n^2 - 3*x^2 ↔
      k*(p : ℤ) = primeNumerator n x d := by
    unfold primeNumerator
    constructor <;> intro h <;> linear_combination -h
  simp only [Solves, modEq_iff_dvd_difference, cubicDefect, quadraticDefect, eqn,
    add_sub_cancel_right, abs_dvd]
  tauto

private theorem quotientCriterion (n x k : ℤ) (p : ℕ) (hk : k ≠ 0) :
    (∃ s, Solves n x k s p) ↔
      Admissible n x ∧ p.Prime ∧ (p : ℤ) ∣ cubicDefect n x k ∧
      ∃ d : ℤ, d ∣ quadraticDefect n x k ∧
        k ∣ primeNumerator n x d ∧ (p : ℤ) = primeNumerator n x d / k := by
  constructor
  · rintro ⟨s, hs⟩
    have h := (shifted n x k (s - 3*x) p).mp (by simpa only [sub_add_cancel] using hs)
    obtain ⟨hx, hp, hpDvd, hd, hn⟩ := h
    refine ⟨hx, hp, hpDvd, s - 3*x, hd, ⟨p, hn.symm⟩, ?_⟩
    rw [← hn, Int.mul_ediv_cancel_left _ hk]
  · rintro ⟨hx, hp, hpDvd, d, hd, hkd, hquot⟩
    refine ⟨d + 3*x, (shifted n x k d p).mpr ⟨hx, hp, hpDvd, hd, ?_⟩⟩
    rw [hquot, Int.mul_ediv_cancel_of_dvd hkd]

private theorem curveCriterion (n x k : ℤ) :
    cubicDefect n x k = 0 ↔ ∃ y : ℤ, k = 8*y ∧ IntegralPoint n x y := by
  unfold cubicDefect
  constructor
  · intro h
    have h64 : k^2 ≡ 0 [ZMOD 64] :=
      Int.modEq_zero_iff_dvd.mpr ⟨cubic n x, sub_eq_zero.mp h⟩
    have hrem := ((Int.mod_modEq k 64).pow 2).trans h64
    have hr8 : (k % 64) % 8 = 0 := by
      have hlo := Int.emod_nonneg k (by norm_num : (64 : ℤ) ≠ 0)
      have hhi := Int.emod_lt_of_pos k (by norm_num : (0 : ℤ) < 64)
      generalize k % 64 = r at hrem hlo hhi ⊢
      interval_cases r <;> norm_num [Int.ModEq] at *
    have hk : (8 : ℤ) ∣ k := Int.dvd_iff_emod_eq_zero.mpr (by omega)
    obtain ⟨y, hy⟩ := hk
    refine ⟨y, hy, ?_⟩
    unfold IntegralPoint
    rw [hy] at h
    nlinarith only [h]
  · rintro ⟨y, rfl, hy⟩
    change y^2 = cubic n x at hy
    linear_combination 64 * hy

private theorem defectBounds (n x k s : ℤ) (p : ℕ) (hs : Solves n x k s p) :
    (cubicDefect n x k ≠ 0 → p ≤ (cubicDefect n x k).natAbs) ∧
    (quadraticDefect n x k ≠ 0 →
      (s - 3*x).natAbs ≤ (quadraticDefect n x k).natAbs) := by
  have h := (shifted n x k (s - 3*x) p).mp (by simpa only [sub_add_cancel] using hs)
  exact ⟨fun hn => by simpa using Int.natAbs_le_of_dvd_ne_zero h.2.2.1 hn,
    Int.natAbs_le_of_dvd_ne_zero h.2.2.2.1⟩

private theorem onCurve (n x y s : ℤ) (p : ℕ) (hy : IntegralPoint n x y) :
    Solves n x (8*y) s p ↔ Admissible n x ∧ p.Prime ∧
      s^2 = (8*y)*(p : ℤ) + 4*n^2 - 3*x^2 ∧ (s - 3*x) ∣ 64*x^2*(x - 1) := by
  have hk := (curveCriterion n x (8*y)).mpr ⟨y, rfl, hy⟩
  have hq : quadraticDefect n x (8*y) = 64*x^2*(x - 1) := by
    unfold quadraticDefect
    unfold cubicDefect cubic at hk
    linear_combination hk
  simp only [Solves, modEq_iff_dvd_difference, abs_dvd]
  change (_ ∧ _ ∧ _ ∣ cubicDefect n x (8*y) ∧ _ ∧ _ ∣ quadraticDefect n x (8*y)) ↔ _
  simp only [hk, hq, dvd_zero, true_and]

private theorem offCurveExample :
    (∃ y : ℤ, IntegralPoint 5 (-4) y) ∧ (¬ ∃ y : ℤ, IntegralPoint 5 (-7) y) ∧
      Solves 5 (-7) 24 (-1) 2 ∧ Solves 5 (-7) 24 (-5) 3 ∧ Solves 5 (-7) 24 (-37) 59 := by
  refine ⟨⟨6, by norm_num [IntegralPoint, cubic]⟩, ?_, ?_⟩
  · rintro ⟨y, hy⟩
    have h : y ^ 2 = -168 := by simpa [IntegralPoint, cubic] using hy
    nlinarith [sq_nonneg y]
  · decide

private theorem positiveRootExample :
    (∃ y : ℤ, IntegralPoint 34 (-2) y) ∧ (¬ ∃ y : ℤ, IntegralPoint 34 (-12) y) ∧
      Solves 34 (-12) 528 76 3 ∧ Solves 34 (-12) 528 188 59 := by
  refine ⟨⟨48, by norm_num [IntegralPoint, cubic]⟩, ?_, by decide⟩
  rintro ⟨y, hy⟩
  have hy' : y*y = 12144 := by simpa [IntegralPoint, cubic, pow_two] using hy
  have hr : 110 = Nat.sqrt 12144 := Nat.eq_sqrt'.mpr (by norm_num)
  have hr' : Int.sqrt 12144 = 110 := by
    change (↑(Nat.sqrt 12144) : ℤ) = 110
    rw [← hr]
    rfl
  have h : Int.sqrt 12144 * Int.sqrt 12144 ≠ 12144 := by norm_num [hr']
  exact h ((Int.exists_mul_self 12144).mp ⟨y, hy'⟩)

private theorem seventeenExample :
    (¬ ∃ y : ℤ, IntegralPoint 17 10 y) ∧ Solves 17 10 84 32 2 ∧ Solves 17 10 84 38 7 := by
  refine ⟨?_, by decide⟩
  rintro ⟨y, hy⟩
  have h : y^2 = -1890 := by simpa [IntegralPoint, cubic] using hy
  nlinarith [sq_nonneg y]

private theorem unboundedCoordinates (n bound : ℤ) :
    ∃ x k s : ℤ, bound < x ∧ 0 < k ∧ 0 < s ∧ Solves n x k s 2 := by
  let x := |n| + |bound| + 1
  let a := 4 + 6*x + 3*x^2 - n^2
  let k := 2*a
  have hx : |n| < x := by dsimp [x]; linarith [abs_nonneg bound]
  have hb : bound < x := by dsimp [x]; linarith [abs_nonneg n, le_abs_self bound]
  have hxn : n < x := (le_abs_self n).trans_lt hx
  have hxneg : -n < x := (neg_le_abs n).trans_lt hx
  have hxpos : 0 < x := (abs_nonneg n).trans_lt hx
  have hsq : 0 ≤ (x - n) * (x + n) :=
    mul_nonneg (by linarith) (by linarith)
  have hkpos : 0 < k := by dsimp [k, a]; nlinarith [sq_nonneg x]
  refine ⟨x, k, 4 + 3*x, hb, hkpos, by linarith, (shifted n x k 4 2).mpr ?_⟩
  refine ⟨⟨hxpos.ne', hxn.ne', hxneg.ne'⟩, by decide, ?_, ?_, ?_⟩
  · exact ⟨2*a^2 - 32*cubic n x, by unfold cubicDefect; dsimp [k]; ring⟩
  · exact ⟨a^2 - 16*(x^2 - n^2*x), by unfold quadraticDefect; dsimp [k]; ring⟩
  · unfold primeNumerator
    dsimp [k, a]
    ring

/-- Multiply the prime powers in a proposed factorization. -/
private def factorProduct (factors : List (ℕ × ℕ)) : ℕ :=
  (factors.map fun f => f.1 ^ f.2).prod

/-- Choose one exponent in the allowed range for each prime power. -/
private def divisorCandidates : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (q, e) :: fs =>
    (List.range (e + 1)).flatMap fun j => (divisorCandidates fs).map (q^j * ·)

private theorem mem_divisorCandidates (fs : List (ℕ × ℕ))
    (hpr : ∀ f ∈ fs, f.1.Prime) {d : ℕ} (hd : d ∣ factorProduct fs) :
    d ∈ divisorCandidates fs := by
  induction fs generalizing d with
  | nil => simpa [factorProduct, divisorCandidates] using hd
  | cons f fs ih =>
    obtain ⟨q, e⟩ := f
    change d ∣ q^e * factorProduct fs at hd
    obtain ⟨u, v, hu, hv, huv⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow (hpr (q, e) (by simp))).mp hu
    have hvmem := ih (fun f hf => hpr f (List.mem_cons_of_mem _ hf)) hv
    exact List.mem_flatMap.mpr
      ⟨j, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨v, hvmem, huv.symm⟩⟩

private def signedCandidates (fs : List (ℕ × ℕ)) : List ℤ :=
  (divisorCandidates fs).flatMap fun (a : ℕ) => [(a : ℤ), -(a : ℤ)]

private theorem mem_signedCandidates {D d : ℤ} {fs : List (ℕ × ℕ)}
    (hf : factorProduct fs = D.natAbs) (hpr : ∀ f ∈ fs, f.1.Prime) (hd : d ∣ D) :
    d ∈ signedCandidates fs := by
  have hdiv : d.natAbs ∣ factorProduct fs := by
    rw [hf]
    exact Int.natAbs_dvd_natAbs.mpr hd
  exact List.mem_flatMap.mpr ⟨d.natAbs, mem_divisorCandidates fs hpr hdiv, by
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using Int.natAbs_eq d⟩

private def computedSolutions (n x k : ℤ) (bound : ℕ) (fs : List (ℕ × ℕ)) :
    Finset (ℕ × ℤ) :=
  ((signedCandidates fs).filterMap fun d =>
    let p := (primeNumerator n x d / k).toNat
    let s := d + 3*x
    if p ≤ bound ∧ s^2 = k*(p : ℤ) + 4*n^2 - 3*x^2 ∧ Solves n x k s p
      then some (p, s) else none).toFinset

private theorem computedSolutionsSpec (n x k s : ℤ) (p bound : ℕ) (hk : k ≠ 0)
    (fs : List (ℕ × ℕ)) (hf : factorProduct fs = (quadraticDefect n x k).natAbs)
    (hpr : ∀ f ∈ fs, f.1.Prime) :
    (p, s) ∈ computedSolutions n x k bound fs ↔ p ≤ bound ∧ Solves n x k s p := by
  unfold computedSolutions
  rw [List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨d, _, hd⟩
    dsimp only at hd
    split at hd
    · rename_i h
      obtain ⟨hprime, hcoord⟩ := Prod.mk.inj (Option.some.inj hd)
      subst p
      subst s
      exact ⟨h.1, h.2.2⟩
    · contradiction
  · rintro ⟨hbound, hs⟩
    let d := s - 3*x
    have hd := (shifted n x k d p).mp (by simpa [d] using hs)
    have hquot : primeNumerator n x d / k = (p : ℤ) := by
      rw [← hd.2.2.2.2, Int.mul_ediv_cancel_left _ hk]
    refine ⟨d, mem_signedCandidates hf hpr hd.2.2.2.1, ?_⟩
    simp [hquot, d, hbound, hs]

/-- Prime-power certificates for the absolute defects in the posted examples. -/
private def factorsFor : ℕ → List (ℕ × ℕ)
  | 5120 => [(2, 10), (5, 1)]
  | 768 => [(2, 8), (3, 1)]
  | 101376 => [(2, 10), (3, 2), (11, 1)]
  | 352512 => [(2, 8), (3, 4), (17, 1)]
  | 51840 => [(2, 7), (3, 4), (5, 1)]
  | 278528 => [(2, 14), (17, 1)]
  | 1040000 => [(2, 7), (5, 4), (13, 1)]
  | _ => []

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem observationsChecked :
    ∀ row ∈ observations,
      row.k = 8*row.y ∧ IntegralPoint row.n row.x row.y ∧
      ∀ (p : ℕ) (s : ℤ), (p ≤ 5000 ∧ Solves row.n row.x row.k s p) ↔
        (p, s) ∈ row.solutions := by
  have checked : observations.all (fun row =>
      let D := (quadraticDefect row.n row.x row.k).natAbs
      let fs := factorsFor D
      decide (row.k = 8*row.y ∧ IntegralPoint row.n row.x row.y ∧
        row.k ≠ 0 ∧ factorProduct fs = D ∧
        fs.all (fun f => decide f.1.Prime) = true ∧
        computedSolutions row.n row.x row.k 5000 fs = row.solutions.toFinset)) = true := by
    decide +kernel
  intro row hrow
  have hall := List.all_eq_true.mp checked row hrow
  obtain ⟨hscale, hpoint, hk, hf, hpr, hset⟩ := of_decide_eq_true hall
  exact ⟨hscale, hpoint, fun p s => by
    have hprime := fun f hf => of_decide_eq_true (List.all_eq_true.mp hpr f hf)
    rw [← computedSolutionsSpec _ _ _ _ _ _ hk _ hf hprime, hset, List.mem_toFinset]⟩

end OMA.CongruentNumberProof

theorem OMA.solution : type_of% @OMA.S_mo_505998.main :=
  ⟨OMA.CongruentNumberProof.shifted,
   OMA.CongruentNumberProof.quotientCriterion,
   OMA.CongruentNumberProof.curveCriterion,
   OMA.CongruentNumberProof.defectBounds,
   OMA.CongruentNumberProof.onCurve,
   OMA.CongruentNumberProof.offCurveExample,
   OMA.CongruentNumberProof.positiveRootExample,
   OMA.CongruentNumberProof.seventeenExample,
   OMA.CongruentNumberProof.unboundedCoordinates,
   OMA.CongruentNumberProof.observationsChecked⟩
