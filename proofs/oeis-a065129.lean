import OMAStatements.S_oeis_a065129

open OMA.S_oeis_a065129

namespace OmaCF

noncomputable def quot (z : ℝ) : ℕ → ℝ
  | 0 => z
  | n + 1 => (Int.fract (quot z n))⁻¹

lemma get_shift (z : ℝ) (p i : ℕ) :
    (GenContFract.of z).s.get? (p + i) = (GenContFract.of (quot z p)).s.get? i := by
  induction p generalizing i with
  | zero => simp [quot]
  | succ p ih =>
    rw [show p + 1 + i = p + (i + 1) by omega, ih, GenContFract.of_s_succ, quot]

lemma tail_eq (z : ℝ) (i j : ℕ)
    (h : (GenContFract.of z).partDens.get? i = (GenContFract.of z).partDens.get? j) :
    (GenContFract.of z).s.get? i = (GenContFract.of z).s.get? j := by
  simp only [GenContFract.partDens, Stream'.Seq.map_get?] at h
  cases hz : (GenContFract.of z).s.get? i <;>
    cases hw : (GenContFract.of z).s.get? j <;> simp_all only [Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq]
  rename_i a b
  have ha : a.a = b.a := (GenContFract.of_partNum_eq_one_and_exists_int_partDen_eq hz).1.trans
    (GenContFract.of_partNum_eq_one_and_exists_int_partDen_eq hw).1.symm
  cases a
  cases b
  congr

lemma frac_limit (z : ℝ) :
    Filter.Tendsto (GenContFract.convs'Aux (GenContFract.of z).s) Filter.atTop
      (nhds (Int.fract z)) := by
  have h := (GenContFract.of_convergence z).sub
    (tendsto_const_nhds (x := (GenContFract.of z).h))
  rw [GenContFract.of_h_eq_floor] at h
  change Filter.Tendsto _ _ (nhds (Int.fract z)) at h
  apply h.congr
  intro i
  rw [show (GenContFract.of z).convs i = (GenContFract.of z).convs' i from
    congrFun (ContFract.convs_eq_convs' (c := ContFract.of z)) i]
  unfold GenContFract.convs'
  rw [GenContFract.of_h_eq_floor]
  ring

lemma period_fract (z : ℝ) (p : ℕ)
    (hp : Function.Periodic (fun i => (GenContFract.of z).partDens.get? i) p) :
    Int.fract (quot z p) = Int.fract z := by
  have hs : (GenContFract.of (quot z p)).s = (GenContFract.of z).s := by
    apply Stream'.Seq.ext
    intro i
    rw [← get_shift, Nat.add_comm p i]
    exact tail_eq z (i + p) i (hp i)
  have h := frac_limit (quot z p)
  rw [hs] at h
  exact tendsto_nhds_unique h (frac_limit z)

lemma mobius (z : ℝ) (hz : Irrational z) (n : ℕ) :
    ∃ a b c d : ℤ, a * d - b * c = (-1) ^ n ∧
      quot z n * ((c : ℝ) * z + d) = (a : ℝ) * z + b := by
  have hq (i : ℕ) : Irrational (quot z i) := by
    induction i with
    | zero => exact hz
    | succ i ih => exact (ih.sub_intCast (Int.floor (quot z i))).inv
  induction n with
  | zero => exact ⟨1, 0, 0, 1, by norm_num, by simp [quot]⟩
  | succ n ih =>
    obtain ⟨a, b, c, d, hdet, heq⟩ := ih
    let k := Int.floor (quot z n)
    refine ⟨c, d, a - k * c, b - k * d, ?_, ?_⟩
    · rw [pow_succ, ← hdet]
      ring
    · have hne : Int.fract (quot z n) ≠ 0 := ((hq n).sub_intCast k).ne_zero
      have hstep : quot z (n + 1) * (quot z n - (k : ℝ)) = 1 := by
        change (Int.fract (quot z n))⁻¹ * Int.fract (quot z n) = 1
        exact inv_mul_cancel₀ hne
      push_cast
      linear_combination -quot z (n + 1) * heq + ((c : ℝ) * z + d) * hstep

lemma pell (m p : ℕ) (hp : Odd p)
    (hi : ∀ i, (GenContFract.of (Real.sqrt (m : ℝ))).partDens.get? i ≠ none)
    (hper : Function.Periodic (fun i => (GenContFract.of (Real.sqrt (m : ℝ))).partDens.get? i) p) :
    ∃ x y : ℤ, x ^ 2 - (m : ℤ) * y ^ 2 = -1 := by
  let z := Real.sqrt (m : ℝ)
  have hz : Irrational z := by
    apply irrational_sqrt_natCast_iff.mpr
    rintro ⟨t, ht⟩
    have ht' : z = ((t : ℤ) : ℝ) := by
      dsimp [z]
      rw [ht]
      push_cast
      rw [Real.sqrt_mul_self (by positivity)]
    have hh := hi 0
    change (GenContFract.of z).partDens.get? 0 ≠ none at hh
    apply hh
    rw [ht', GenContFract.partDens, GenContFract.of_s_of_int]
    simp
  have hsq : z ^ 2 = (m : ℝ) := Real.sq_sqrt (by positivity)
  have hfr := period_fract z p hper
  obtain ⟨a, b, c, d, hdet, heq⟩ := mobius z hz p
  let k := Int.floor (quot z p) - Int.floor z
  have hq : quot z p = z + (k : ℝ) := by
    dsimp [k]
    push_cast
    unfold Int.fract at hfr
    linarith
  rw [hq] at heq
  let A := a - k * c
  let B := b - k * d
  have hlin : ((A - d : ℤ) : ℝ) * z = (((m : ℤ) * c - B : ℤ) : ℝ) := by
    dsimp [A, B]
    push_cast
    linear_combination -heq + (c : ℝ) * hsq
  have hAd : A = d := by
    by_contra hn
    have hn' : ((A - d : ℤ) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hn
    apply hz.ne_rational ((m : ℤ) * c - B) (A - d)
    apply (eq_div_iff hn').2
    rw [mul_comm, hlin]
  have hB : B = (m : ℤ) * c := by
    rw [hAd, sub_self, Int.cast_zero, zero_mul] at hlin
    have hh : (m : ℤ) * c - B = 0 := by exact_mod_cast hlin.symm
    omega
  refine ⟨d, c, ?_⟩
  have hh : A * d - B * c = (-1 : ℤ) ^ p := by
    dsimp [A, B]
    linear_combination hdet
  rw [hAd, hB, hp.neg_one_pow] at hh
  linear_combination hh

lemma mem_of_pell (m p : ℕ) (hd : p ∣ m) (ho : Odd p)
    (h : ∃ x y : ℤ, x ^ 2 - (m : ℤ) * y ^ 2 = -1) : inA004613 p := by
  obtain ⟨x, y, h⟩ := h
  obtain ⟨k, hk⟩ := ho
  obtain ⟨b, hb⟩ := hd
  have hb' : (m : ℤ) = (p : ℤ) * (b : ℤ) := by exact_mod_cast hb
  have hk' : (p : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hk
  have hbase : 1 + ((x.natAbs : ℤ)) ^ 2 = (p : ℤ) * ((b : ℤ) * y ^ 2) := by
    rw [Int.natAbs_sq]
    rw [hb'] at h
    linear_combination h
  have hfac : 4 * (k : ℤ)^2 - 1 = (p : ℤ) * ((p : ℤ)-2) := by rw [hk']; ring
  refine ⟨k * x.natAbs + p, by omega, ?_⟩
  have hdiv : (p : ℤ) ∣ 1 + 4 * ((k : ℤ) * (x.natAbs : ℤ) + p)^2 := by
    refine ⟨(b : ℤ) * y^2 + ((p : ℤ)-2) * (x.natAbs : ℤ)^2 + 8 * (k : ℤ) * (x.natAbs : ℤ) + 4 * (p : ℤ), ?_⟩
    linear_combination hbase + (x.natAbs : ℤ)^2 * hfac
  exact_mod_cast hdiv

end OmaCF

theorem OMA.solution : type_of% @OMA.S_oeis_a065129.main := by
  intro m hm hd
  by_cases he : Even (a003285 m)
  · exact Or.inl he
  · have ho : Odd (a003285 m) := Nat.not_even_iff_odd.mp he
    have hn : a003285 m ≠ 0 := by
      intro hz
      apply he
      rw [hz]
      exact ⟨0, rfl⟩
    have hp := Nat.nth_mem_of_ne_zero (show Nat.nth _ 0 ≠ 0 from hn)
    exact Or.inr (OmaCF.mem_of_pell m _ hd ho (OmaCF.pell m _ ho hp.2.1 hp.2.2))