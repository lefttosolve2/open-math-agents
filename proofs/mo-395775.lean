import OMAStatements.S_mo_395775

open OMA.S_mo_395775

theorem OMA.solution : type_of% @OMA.S_mo_395775.main := by
  intro p _ A _ _ 𝒜 _ d hd_deg _ hleib hcomm hacyc σ w hw f hf_deg hf_d n hn a ha
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  rcases Nat.even_or_odd n with hev | hodd
  · have hda : d a ∈ 𝒜 (n + 1) := hd_deg n a ha
    have hcom : a * d a = d a * a := by
      have h := hcomm n (n + 1) a ha (d a) hda
      have he : Even (n * (n + 1)) := hev.mul_right _
      rw [he.neg_one_pow] at h
      simpa using h
    have hpow : ∀ k : ℕ, d (a ^ (k + 1)) = (k + 1) • (a ^ k * d a) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have h1 : d (a * a ^ (k + 1)) = d a * a ^ (k + 1) + (-1) ^ n * (a * d (a ^ (k + 1))) :=
          hleib n a ha _
        rw [hev.neg_one_pow, one_mul, ih] at h1
        have hc : Commute (a ^ (k + 1)) (d a) :=
          Commute.pow_left (a := a) (b := d a) hcom (k + 1)
        have h2 : d a * a ^ (k + 1) = a ^ (k + 1) * d a := hc.eq.symm
        have h3 : a * (a ^ k * d a) = a ^ (k + 1) * d a := by rw [pow_succ', mul_assoc]
        rw [pow_succ' a (k + 1), h1, h2, mul_smul_comm, h3, add_comm, ← succ_nsmul]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hp
    have hk' : k + 1 = p := hk.symm
    have hd0 : d (a ^ p) = 0 := by
      have h := hpow k
      rw [hk'] at h
      rw [h, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]
    have hmem : a ^ p ∈ 𝒜 (p • n) := SetLike.pow_mem_graded p ha
    have hpos : 0 < p • n := by
      rw [smul_eq_mul]; exact Nat.mul_pos (Nat.pos_of_ne_zero hp) hn
    obtain ⟨b, _, hb⟩ := hacyc (p • n) hpos _ hmem hd0
    have hfp : (f a) ^ p = 0 := by
      rw [← map_pow, ← hb, hf_d]
    exact pow_eq_zero_iff hp |>.mp hfp
  · ext m
    by_contra h
    have hm := hf_deg n a ha h
    have hev : Even (Finsupp.weight w m) := by
      rw [Finsupp.weight_apply, Finsupp.sum]
      refine Finset.sum_induction _ Even (fun x y hx hy => hx.add hy) ⟨0, rfl⟩ ?_
      intro s _
      simp only [smul_eq_mul]
      exact (hw s).mul_left _
    rw [hm] at hev
    exact (Nat.not_even_iff_odd.mpr hodd) hev
