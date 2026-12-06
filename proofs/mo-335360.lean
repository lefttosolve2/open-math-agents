import OMAStatements.S_mo_335360

-- Problem: Generalization of a theorem of Frobenius
-- Upstream: formal-conjectures statements/mo-335360.lean:0 (declaration OMA.S_mo_335360.main)
-- Credit: @Faisven22

theorem OMA.solution : type_of% @OMA.S_mo_335360.main := by
  intro G _ _ _ n hn
  have hd_pos : 0 < Nat.card G := Nat.card_pos
  obtain ⟨k, hk⟩ := hn
  have hn_pos : 0 < n := by
    by_contra h
    have : n = 0 := Nat.eq_zero_of_not_pos h
    simp [this] at hk
    omega
  have hk_pos : 0 < k := by
    by_contra h
    have : k = 0 := Nat.eq_zero_of_not_pos h
    simp [this] at hk
    omega
  obtain ⟨a, ha⟩ := ‹IsCyclic G›
  have htop : Subgroup.zpowers a = ⊤ := eq_top_iff.mpr fun g _ => ha g
  have hord : orderOf a = Nat.card G := by
    rw [← Nat.card_zpowers, htop]
    exact Nat.card_congr Subgroup.topEquiv.toEquiv
  have hpow_d : a ^ (Nat.card G) = 1 := by
    rw [← hord]
    exact pow_orderOf_eq_one a
  let f : Fin n → {g : G // g ^ n = 1} := fun i =>
    ⟨a ^ (k * i.val), by
      rw [← pow_mul, show k * i.val * n = Nat.card G * i.val by rw [hk]; ring, pow_mul, hpow_d,
        one_pow]⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro i j hij
      have heq : a ^ (k * i.val) = a ^ (k * j.val) := congrArg Subtype.val hij
      have hmod : k * i.val % orderOf a = k * j.val % orderOf a :=
        pow_inj_mod.mp heq
      rw [hord, hk] at hmod
      have hi : k * i.val < n * k := by nlinarith [i.isLt]
      have hj : k * j.val < n * k := by nlinarith [j.isLt]
      rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left hk_pos hmod)
    · rintro ⟨g, hg⟩
      have hfin : IsOfFinOrder a := isOfFinOrder_of_finite a
      obtain ⟨m, hm⟩ := (mem_powers_iff_mem_zpowers.mpr (ha g))
      let r := m % Nat.card G
      have hr_lt : r < Nat.card G := Nat.mod_lt m hd_pos
      have hgr : a ^ r = g := by
        rw [← hm]
        have := pow_mod_orderOf a m
        rwa [hord] at this
      have hpow : a ^ (r * n) = 1 := by
        rw [pow_mul, hgr, hg]
      have hdvd : Nat.card G ∣ r * n := by
        rw [← hord]
        exact orderOf_dvd_iff_pow_eq_one.mpr hpow
      rw [hk] at hdvd
      have hkdvd : k ∣ r := by
        have : n * k ∣ n * r := by simpa [Nat.mul_comm] using hdvd
        exact (Nat.mul_dvd_mul_iff_left hn_pos).mp this
      obtain ⟨q, hq⟩ := hkdvd
      have hq_lt : q < n := by
        rw [hq, hk] at hr_lt
        nlinarith
      refine ⟨⟨q, hq_lt⟩, Subtype.ext ?_⟩
      change a ^ (k * q) = g
      rw [← hq, hgr]
  have hequiv := Equiv.ofBijective f hbij
  rw [← Nat.card_congr hequiv, Nat.card_fin]
