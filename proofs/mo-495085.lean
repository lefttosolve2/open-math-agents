import OMAStatements.S_mo_495085

open OMA.S_mo_495085 Filter Set
open scoped Topology

private theorem mass_nonneg (v : List ℝ) : 0 ≤ mass v := by
  induction v with
  | nil => simp [mass]
  | cons a v ih => exact add_nonneg (sq_nonneg a) ih

private theorem head_bound (v : List ℝ) : (v.headD 0) ^ 2 ≤ mass v := by
  cases v with
  | nil => simp [mass]
  | cons a v => exact le_add_of_nonneg_right (mass_nonneg v)

private theorem last_bound (v : List ℝ) : (v.getLastD 0) ^ 2 ≤ mass v := by
  induction v with
  | nil => simp [mass]
  | cons a v ih =>
    cases v with
    | nil => simp [mass]
    | cons b w =>
      exact ih.trans (le_add_of_nonneg_left (sq_nonneg a))

private theorem mass_append (u v : List ℝ) : mass (u ++ v) = mass u + mass v := by
  simp [mass, List.sum_append]

private theorem energy_append (c : ℝ) (k : ℕ) (u v : List ℝ) :
    energy c k (u ++ v) = energy c k u + energy c (k + u.length) v +
      2 * u.getLastD 0 * v.headD 0 := by
  induction u generalizing k with
  | nil => simp [energy]
  | cons a u ih =>
    cases u with
    | nil => simp [energy]; ring
    | cons b w =>
      have he : (a :: b :: w).getLastD (0 : ℝ) = (b :: w).getLastD 0 := rfl
      simp only [List.cons_append, List.length_cons, energy, List.headD_cons, he]
      rw [show k + (w.length + 1 + 1) = k + 1 + (w.length + 1) by omega]
      have h := ih (k + 1)
      simp only [List.cons_append, List.length_cons, energy] at h
      linarith only [h]

private theorem energy_lower (c : ℝ) (hc : 0 ≤ c) (k : ℕ) (v : List ℝ) :
    ((k : ℝ) * c - 2) * mass v + (v.headD 0) ^ 2 ≤ energy c k v := by
  induction v generalizing k with
  | nil => simp [energy, mass]
  | cons a v ih =>
    have h := ih (k + 1)
    have hsq := sq_nonneg (a + v.headD 0)
    have hm := mul_nonneg hc (mass_nonneg v)
    simp only [mass, List.map_cons, List.sum_cons, List.headD_cons, energy] at *
    push_cast at h
    nlinarith only [h, hsq, hm]

private theorem energy_bound (c : ℝ) (N k : ℕ) (v : List ℝ) (hv : k + v.length ≤ N) :
    (-(N : ℝ) * |c| - 2) * mass v + (v.headD 0) ^ 2 ≤ energy c k v := by
  induction v generalizing k with
  | nil => simp [mass, energy]
  | cons a v ih =>
    have hk : (k : ℝ) ≤ N := by exact_mod_cast (show k ≤ N by simp at hv; omega)
    have hc : -(N : ℝ) * |c| ≤ (k : ℝ) * c := by
      calc
        -(N : ℝ) * |c| ≤ -(k : ℝ) * |c| :=
          mul_le_mul_of_nonneg_right (neg_le_neg hk) (abs_nonneg _)
        _ = (k : ℝ) * (-|c|) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (neg_abs_le c) (Nat.cast_nonneg _)
    have h := ih (k + 1) (by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hv)
    have hc' := mul_le_mul_of_nonneg_right hc (sq_nonneg a)
    have hsq := sq_nonneg (a + v.headD 0)
    simp only [mass, List.map_cons, List.sum_cons, List.headD_cons, energy] at *
    nlinarith only [h, hc', hsq]

private theorem values_bdd (c : ℝ) (n : ℕ) : BddBelow (RayleighValues c n) := by
  refine ⟨-((n + 1 : ℕ) : ℝ) * |c| - 2, ?_⟩
  rintro q ⟨v, hv, hp, rfl⟩
  apply (le_div_iff₀ hp).mpr
  have h := energy_bound c (n + 1) 0 v (by simp [hv])
  linarith only [h, sq_nonneg (v.headD 0)]

private theorem energy_zeros (c : ℝ) (k n : ℕ) :
    energy c k (List.replicate n 0) = 0 := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, energy, ih]

private theorem values_zero (c : ℝ) (n : ℕ) : 0 ∈ RayleighValues c n := by
  refine ⟨1 :: List.replicate n 0, by simp, ?_, ?_⟩
  · simp [mass]
  · cases n <;> simp [List.replicate_succ, energy, energy_zeros]

private theorem smallest_nonpos (c : ℝ) (n : ℕ) : smallest c n ≤ 0 :=
  csInf_le (values_bdd c n) (values_zero c n)

private theorem anti (c : ℝ) : Antitone (smallest c) := by
  apply antitone_nat_of_succ_le
  intro n
  apply le_csInf ⟨0, values_zero c n⟩
  rintro q ⟨v, hv, hp, rfl⟩
  apply csInf_le (values_bdd c (n + 1))
  refine ⟨v ++ [0], by simp [hv, Nat.add_comm], ?_, ?_⟩
  · simpa [mass_append, mass] using hp
  · simp [mass, energy_append, energy]

private theorem lower (c : ℝ) (hc : 0 ≤ c) (n : ℕ) : -2 ≤ smallest c n := by
  apply le_csInf ⟨0, values_zero c n⟩
  rintro q ⟨v, _, hp, rfl⟩
  apply (le_div_iff₀ hp).mpr
  have h := energy_lower c hc 0 v
  simp only [Nat.cast_zero, zero_mul, zero_sub] at h
  linarith only [h, sq_nonneg (v.headD 0)]

private theorem limit_exists (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (smallest c) atTop (𝓝 (⨅ n, smallest c n)) :=
  tendsto_atTop_ciInf (anti c) ⟨-2, by rintro _ ⟨n, rfl⟩; exact lower c hc n⟩

private def alternating : ℕ → ℝ → List ℝ
  | 0, _ => []
  | n + 1, a => a :: alternating n (-a)

private theorem alt_length (n : ℕ) (a : ℝ) : (alternating n a).length = n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [alternating, ih]

private theorem alt_mass (n : ℕ) (a : ℝ) (ha : a ^ 2 = 1) :
    mass (alternating n a) = n := by
  induction n generalizing a with
  | zero => simp [alternating, mass]
  | succ n ih =>
    have h := ih (-a) (by simpa using ha)
    change a ^ 2 + mass (alternating n (-a)) = (n.succ : ℝ)
    rw [ha, h, Nat.cast_succ, add_comm]

private theorem alt_energy (n k : ℕ) (a : ℝ) (ha : a ^ 2 = 1) :
    energy 0 k (alternating (n + 1) a) = -2 * (n : ℝ) := by
  induction n generalizing k a with
  | zero => simp [alternating, energy]
  | succ n ih =>
    have h := ih (k + 1) (-a) (by simpa using ha)
    change (k : ℝ) * 0 * a ^ 2 + 2 * a * (-a) +
      energy 0 (k + 1) (alternating (n + 1) (-a)) = _
    rw [h]
    push_cast
    nlinarith only [ha]

private theorem constant_limit : Tendsto (smallest 0) atTop (𝓝 (-2)) := by
  have hb : BddBelow (range (smallest 0)) := ⟨-2, by rintro _ ⟨n, rfl⟩; exact lower 0 le_rfl n⟩
  have hlow : -2 ≤ ⨅ n, smallest 0 n := le_ciInf (lower 0 le_rfl)
  have hu (n : ℕ) : smallest 0 n ≤ -2 + 2 / ((n : ℝ) + 1) := by
    have hsq : (1 : ℝ) ^ 2 = 1 := by norm_num
    have hn : 0 < (n : ℝ) + 1 := by positivity
    apply csInf_le (values_bdd 0 n)
    refine ⟨alternating (n + 1) 1, alt_length _ _, ?_, ?_⟩
    · rw [alt_mass _ _ hsq]
      positivity
    · rw [alt_mass _ _ hsq, alt_energy _ _ _ hsq, Nat.cast_add, Nat.cast_one]
      field_simp
      ring
  have hdiv : Tendsto (fun n : ℕ => 2 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have hN : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun n => by linarith) tendsto_natCast_atTop_atTop
    have h := tendsto_inv_atTop_zero.comp hN
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul h (a := (2 : ℝ))
  have htest : Tendsto (fun n : ℕ => -2 + 2 / ((n : ℝ) + 1)) atTop (𝓝 (-2)) := by
    simpa using tendsto_const_nhds.add hdiv
  have hhigh : (⨅ n, smallest 0 n) ≤ -2 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds htest (fun n => (ciInf_le hb n).trans (hu n))
  simpa only [le_antisymm hhigh hlow] using limit_exists 0 le_rfl

private theorem negative_limit (c : ℝ) (hc : c < 0) :
    Tendsto (smallest c) atTop atBot := by
  have hlast (n : ℕ) : (List.replicate n (0 : ℝ)).getLastD 0 = 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      cases n with
      | zero => rfl
      | succ n => exact ih
  have hle (n : ℕ) : smallest c n ≤ (n : ℝ) * c := by
    apply csInf_le (values_bdd c n)
    refine ⟨List.replicate n 0 ++ [1], by simp, ?_, ?_⟩
    · simp [mass]
    · rw [energy_append, hlast]
      simp [energy_zeros, energy, mass]
  apply tendsto_atBot.2
  intro b
  obtain ⟨n, hn⟩ := exists_nat_gt (b / c)
  filter_upwards [eventually_ge_atTop n] with m hm
  exact (hle m).trans ((div_le_iff_of_neg hc).mp (show b / c ≤ (m : ℝ) from
    hn.le.trans (by exact_mod_cast hm)))

private theorem approximation (c : ℝ) (hc : 0 < c) (n : ℕ)
    (hn : 2 < ((n : ℝ) + 1) * c) :
    smallest c n - (((n : ℝ) + 1) * c - 2)⁻¹ ≤ ⨅ m, smallest c m := by
  let b : ℝ := ((n : ℝ) + 1) * c - 2
  have hb : 0 < b := sub_pos.mpr hn
  let d : ℝ := smallest c n - b⁻¹
  have hd : d ≤ 0 := sub_nonpos.mpr ((smallest_nonpos c n).trans (inv_nonneg.mpr hb.le))
  apply le_ciInf
  intro m
  by_cases hmn : m ≤ n
  · exact (sub_le_self _ (inv_nonneg.mpr hb.le)).trans ((anti c) hmn)
  apply le_csInf ⟨0, values_zero c m⟩
  rintro q ⟨v, hlen, hm, rfl⟩
  apply (le_div_iff₀ hm).mpr
  let u := v.take (n + 1)
  let w := v.drop (n + 1)
  have hu : u.length = n + 1 := by
    simp [u, hlen, min_eq_left (by omega : n + 1 ≤ m + 1)]
  have huv : u ++ w = v := List.take_append_drop _ _
  have hmu := mass_nonneg u
  have hmw := mass_nonneg w
  have hprefix : smallest c n * mass u ≤ energy c 0 u := by
    by_cases hs : 0 < mass u
    · exact (le_div_iff₀ hs).mp (csInf_le (values_bdd c n) ⟨u, hu, hs, rfl⟩)
    · have hs0 := le_antisymm (le_of_not_gt hs) hmu
      have he := energy_lower c hc.le 0 u
      rw [hs0, mul_zero] at he ⊢
      linarith only [he, sq_nonneg (u.headD 0)]
  have htail' := energy_lower c hc.le (n + 1) w
  have htail : b * (w.headD 0) ^ 2 ≤ energy c (n + 1) w := by
    have hs := mul_le_mul_of_nonneg_left (head_bound w) hb.le
    push_cast at htail'
    linarith only [hs, htail', sq_nonneg (w.headD 0)]
  have hcros : -(b⁻¹ * (u.getLastD 0) ^ 2 + b * (w.headD 0) ^ 2) ≤
      2 * u.getLastD 0 * w.headD 0 := by
    have h := mul_nonneg (inv_nonneg.mpr hb.le)
      (sq_nonneg (u.getLastD 0 + b * w.headD 0))
    have hbb := inv_mul_cancel₀ hb.ne'
    have hh : b⁻¹ * (u.getLastD 0 + b * w.headD 0) ^ 2 =
        b⁻¹ * (u.getLastD 0) ^ 2 + 2 * u.getLastD 0 * w.headD 0 + b * (w.headD 0) ^ 2 := by
      field_simp
      ring
    rw [hh] at h
    linarith only [h]
  have hlast := mul_le_mul_of_nonneg_left (last_bound u) (inv_nonneg.mpr hb.le)
  have hw := mul_nonpos_of_nonpos_of_nonneg hd hmw
  have he := energy_append c 0 u w
  rw [huv, zero_add, hu] at he
  have hm' : mass v = mass u + mass w := by rw [← mass_append, huv]
  change d * mass v ≤ energy c 0 v
  rw [hm', mul_add]
  dsimp [d]
  rw [sub_mul]
  linarith only [he, hprefix, htail, hcros, hlast, hw]

theorem OMA.solution : type_of% @OMA.S_mo_495085.main := by
  refine ⟨negative_limit, constant_limit, fun c hc => ⟨⨅ n, smallest c n, limit_exists c hc.le, ?_⟩⟩
  have hb : BddBelow (range (smallest c)) := ⟨-2, by rintro _ ⟨n, rfl⟩; exact lower c hc.le n⟩
  exact fun n hn => ⟨approximation c hc n hn, ciInf_le hb n⟩
