import OMAStatements.S_mo_335360

theorem OMA.solution : type_of% @OMA.S_mo_335360.main := by
  intro G _ _ _ n hndvd
  haveI : Fintype G := Fintype.ofFinite G
  have hcard_pos : 0 < Nat.card G := Nat.card_pos
  rcases hndvd with ⟨m, hm⟩
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, mul_zero] at hm
    omega
  obtain ⟨x, hx⟩ := IsCyclic.exists_generator (α := G)
  have hord : orderOf x = Nat.card G := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hx]
  let f : Fin n → {g : G // g ^ n = 1} := fun j =>
    ⟨x ^ (j.val * m), by
      rw [← pow_mul, show j.val * m * n = (n * m) * j.val by ring, ← hm, ← hord,
        pow_mul, pow_orderOf_eq_one, one_pow]⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · intro j₁ j₂ heq
      have hpow : x ^ (j₁.val * m) = x ^ (j₂.val * m) := congrArg Subtype.val heq
      have hlt1 : j₁.val * m < orderOf x := by
        rw [hord, hm]
        have : j₁.val < n := j₁.isLt
        nlinarith
      have hlt2 : j₂.val * m < orderOf x := by
        rw [hord, hm]
        have : j₂.val < n := j₂.isLt
        nlinarith
      have hmul : j₁.val * m = j₂.val * m := by
        have hmod := pow_injOn_Iio_orderOf hlt1 hlt2 hpow
        exact hmod
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hm_pos hmul)
    · rintro ⟨g, hg⟩
      have hmem : g ∈ Subgroup.zpowers x := hx g
      rw [Subgroup.mem_zpowers_iff] at hmem
      rcases hmem with ⟨k, rfl⟩
      have hk_nat : ∃ r < orderOf x, x ^ r = x ^ k := by
        refine ⟨(k % (orderOf x : ℤ)).toNat, ?_, ?_⟩
        · have hpos : (0 : ℤ) < (orderOf x : ℤ) := by exact_mod_cast (hord ▸ hcard_pos)
          have hmod_nonneg : 0 ≤ k % (orderOf x : ℤ) := Int.emod_nonneg k hpos.ne'
          have hmod_lt : k % (orderOf x : ℤ) < (orderOf x : ℤ) := Int.emod_lt_of_pos k hpos
          omega
        · have hpos : (0 : ℤ) < (orderOf x : ℤ) := by exact_mod_cast (hord ▸ hcard_pos)
          have hmod_nonneg : 0 ≤ k % (orderOf x : ℤ) := Int.emod_nonneg k hpos.ne'
          rw [← zpow_natCast, Int.toNat_of_nonneg hmod_nonneg]
          exact zpow_mod_orderOf x k
      rcases hk_nat with ⟨r, hr_lt, hr_eq⟩
      rw [← hr_eq, ← pow_mul] at hg
      have hdvd : orderOf x ∣ r * n := orderOf_dvd_of_pow_eq_one hg
      rw [hord, hm] at hdvd
      have hm_dvd : m ∣ r := by
        rcases hdvd with ⟨q, hq⟩
        have hn_pos : 0 < n := by
          by_contra h0
          have hn0 : n = 0 := by omega
          rw [hn0, zero_mul] at hm
          omega
        refine ⟨q, ?_⟩
        have : r * n = (m * q) * n := by linarith
        exact Nat.eq_of_mul_eq_mul_right hn_pos this
      rcases hm_dvd with ⟨j, rfl⟩
      have hj_lt : j < n := by
        rw [hord, hm] at hr_lt
        nlinarith
      refine ⟨⟨j, hj_lt⟩, Subtype.ext ?_⟩
      dsimp [f]
      rw [mul_comm, hr_eq]
  have heq := Nat.card_congr (Equiv.ofBijective f hf_bij)
  rw [Nat.card_fin] at heq
  exact heq.symm
