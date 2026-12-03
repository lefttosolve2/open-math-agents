import OMAStatements.S_mo_324534

open OMA.S_mo_324534 in
theorem OMA.solution : type_of% @OMA.S_mo_324534.main := by
  intro n w hw hwn hgcd
  set d := Nat.gcd n w with hd
  have hdn : d ∣ n := Nat.gcd_dvd_left n w
  have hdw : d ∣ w := Nat.gcd_dvd_right n w
  let h : ℕ → ℤ := fun r => if r = 0 then 1 else if r = 1 then -1 else 0
  have P : ∀ c, ∑ s ∈ Finset.range d, h ((c + s) % d) = 0 := by
    intro c
    induction c with
    | zero =>
      obtain ⟨e, he⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
      rw [he, Finset.sum_range_succ', Finset.sum_range_succ']
      have : ∀ s ∈ Finset.range e, h ((0 + (s + 1 + 1)) % (e + 2)) = 0 := by
        intro s hs
        have hs' := Finset.mem_range.mp hs
        rw [zero_add, Nat.mod_eq_of_lt (by omega)]
        simp [h]
      rw [Finset.sum_congr rfl this]
      simp [h, Nat.mod_eq_of_lt (show 1 < e + 2 by omega)]
    | succ c ih =>
      have e1 := Finset.sum_range_succ' (fun s => h ((c + s) % d)) d
      have e2 := Finset.sum_range_succ (fun s => h ((c + s) % d)) d
      have e3 : h ((c + d) % d) = h ((c + 0) % d) := by simp
      have e4 : ∀ s, h ((c + 1 + s) % d) = h ((c + (s + 1)) % d) := fun s => by
        rw [show c + 1 + s = c + (s + 1) by ring]
      simp only [e4]
      linarith
  have B : ∀ i q, ∑ t ∈ Finset.range (d * q), h ((i + t) % d) = 0 := by
    intro i q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show d * (q + 1) = d * q + d by ring, Finset.sum_range_add, ih, zero_add]
      have := P (i + d * q)
      simpa only [add_assoc] using this
  let v : Fin n → ℤ := fun j => h (j.val % d)
  have hn0 : 0 < n := by omega
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨v, ?_, ?_⟩
  · intro hv
    have := congrFun hv ⟨0, hn0⟩
    simp [v, h] at this
  · funext i
    let f : ℕ → Fin n := fun t => ⟨(i.val + t) % n, Nat.mod_lt _ hn0⟩
    have hinj : Set.InjOn f (Finset.range w) := by
      intro a ha b hb hab
      have ha' : a < n := lt_of_lt_of_le (Finset.mem_range.mp ha) hwn
      have hb' : b < n := lt_of_lt_of_le (Finset.mem_range.mp hb) hwn
      have h1 : (i.val + a) % n = (i.val + b) % n := congrArg Fin.val hab
      have h2 : a ≡ b [MOD n] := Nat.ModEq.add_left_cancel' i.val h1
      unfold Nat.ModEq at h2
      rwa [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h2
    have hfilter : (Finset.univ.filter fun j : Fin n => ∃ t < w, (i.val + t) % n = j.val) =
        (Finset.range w).image f := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_range, f]
      constructor
      · rintro ⟨t, ht, hj⟩
        exact ⟨t, ht, Fin.ext hj⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨t, ht, rfl⟩
    simp only [Matrix.mulVec, dotProduct, cyclicBand, Matrix.of_apply, ite_mul, one_mul,
      zero_mul, Pi.zero_apply]
    rw [← Finset.sum_filter, hfilter, Finset.sum_image hinj]
    obtain ⟨q, hq⟩ := hdw
    rw [hq, ← B i.val q]
    apply Finset.sum_congr rfl
    intro t _
    simp only [v, f]
    rw [Nat.mod_mod_of_dvd _ hdn]
