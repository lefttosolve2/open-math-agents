import OMAStatements.S_mo_288941

open OMA.S_mo_288941

theorem OMA.solution : type_of% @OMA.S_mo_288941.main := by
  classical
  intro V _ c hc
  let F := fun w : V => {v : V // c v = w}
  letI (w : V) : Finite (F w) := Nat.finite_of_card_ne_zero (by rw [hc w]; decide)
  letI (w : V) : Fintype (F w) := Fintype.ofFinite _
  have hcard (w : V) : Fintype.card (F w) = 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact hc w
  have hlp (f : V → ℂ) : Memℓp f 2 ↔ Summable (fun v => ‖f v‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (memℓp_gen_iff (p := 2) (f := f) (by norm_num))
  constructor
  · intro f hf
    have hs := (hlp f).1 hf
    let e := Equiv.sigmaFiberEquiv c
    let q : (Σ w, F w) → ℝ := fun x => ‖f (c (e x))‖ ^ 2
    have hq (w : V) (v : F w) : q ⟨w, v⟩ = ‖f w‖ ^ 2 := by
      change ‖f (c v.val)‖ ^ 2 = _
      rw [v.property]
    have hsum (w : V) : (∑' v : F w, q ⟨w,v⟩) = 2 * ‖f w‖ ^ 2 := by
      simp only [hq, tsum_fintype, Finset.sum_const, Finset.card_univ, hcard, two_nsmul, two_mul]
    have hqs : Summable q := by
      apply (summable_sigma_of_nonneg (fun x => by dsimp [q]; positivity)).2
      refine ⟨fun w => Summable.of_finite, ?_⟩
      simpa only [hsum] using hs.mul_left 2
    refine ⟨(hlp _).2 (e.summable_iff.mp hqs), ?_⟩
    calc
      (∑' v, ‖f (c v)‖ ^ 2) = ∑' x, q x := (e.tsum_eq _).symm
      _ = ∑' w, ∑' v : F w, q ⟨w,v⟩ := hqs.tsum_sigma
      _ = ∑' w, 2 * ‖f w‖ ^ 2 := tsum_congr hsum
      _ = 2 * ∑' w, ‖f w‖ ^ 2 := hs.tsum_mul_left 2
  · let w : V := Classical.choice ‹Nonempty V›
    obtain ⟨a, b, hab, _⟩ := Nat.card_eq_two_iff.mp (hc w)
    have hne : a.val ≠ b.val := fun h => hab (Subtype.ext h)
    let g : V → ℂ := fun v => if v = a.val then 1 else if v = b.val then -1 else 0
    have hg (v : V) (hv : v ∉ ({a.val, b.val} : Finset V)) : g v = 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      simp [g, hv.1, hv.2]
    refine ⟨g, (hlp g).2 ?_, ?_, ?_⟩
    · apply summable_of_ne_finset_zero (s := {a.val, b.val})
      intro v hv
      simp [hg v hv]
    · intro h
      have he := congrFun h a.val
      simpa [g] using he
    · intro f _
      rw [tsum_eq_sum (s := {a.val, b.val})]
      · simp [Finset.sum_insert, hne, Ne.symm hne, g, a.property, b.property]
      · intro v hv
        simp [hg v hv]
