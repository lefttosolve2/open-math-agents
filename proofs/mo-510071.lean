import OMAStatements.S_mo_510071

private theorem neg_one_pow_mul_self {K : Type} [CommRing K] (n : ℕ) :
    ((-1 : K) ^ n) * ((-1 : K) ^ n) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    calc ((-1 : K) ^ n * -1) * ((-1 : K) ^ n * -1)
        = ((-1 : K) ^ n * (-1 : K) ^ n) * ((-1 : K) * (-1 : K)) := by
          rw [mul_assoc, mul_left_comm (-1 : K) ((-1 : K) ^ n) (-1 : K), ← mul_assoc]
      _ = 1 * 1 := by rw [ih, neg_mul_neg, one_mul]
      _ = 1 := one_mul 1

private theorem smul_fin_sum {K M : Type} [CommRing K] [AddCommGroup M] [Module K M]
    {n : ℕ} (r : K) (f : Fin n → M) :
    r • (∑ i : Fin n, f i) = ∑ i : Fin n, r • f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, smul_add, ih]

private theorem lift_fin_tuple {G H : Type} (π : G → H) (hsurj : ∀ h, ∃ g, π g = h) :
    ∀ (n : ℕ) (gH : Fin n → H), ∃ g : Fin n → G, ∀ i : Fin n, π (g i) = gH i := by
  intro n
  induction n with
  | zero =>
    intro gH
    exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro gH
    obtain ⟨g0, hg0⟩ := ih (fun j : Fin n => gH ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self n)⟩)
    obtain ⟨gn, hgn⟩ := hsurj (gH ⟨n, Nat.lt_succ_self n⟩)
    refine ⟨fun i => if h : i.1 < n then g0 ⟨i.1, h⟩ else gn, fun i => ?_⟩
    by_cases h : i.1 < n
    · simp only [h, ↓reduceDIte]
      exact hg0 ⟨i.1, h⟩
    · simp only [h, ↓reduceDIte]
      have hi : i = ⟨n, Nat.lt_succ_self n⟩ := by
        apply Fin.ext
        dsimp only
        have hi2 := i.2
        omega
      rw [hi, hgn]

private theorem finite_group_cohomology_vanishing
    (H K M : Type) [Group H] [CommRing K] [AddCommGroup M] [Module K M]
    (m : ℕ) (e : Fin m ≃ H) (m_inv : K) (hm : (m : K) * m_inv = 1)
    (act : H → M →ₗ[K] M) (p : ℕ)
    (c : (Fin (p + 1) → H) → M)
    (hc : ∀ g : Fin (p + 2) → H,
      act (g ⟨0, Nat.succ_pos (p + 1)⟩) (c (fun j => g ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)) +
      (∑ i : Fin (p + 1), ((-1 : K) ^ (i.1 + 1)) • c (fun j =>
        if _ : j.1 < i.1 then g ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self (p + 1))⟩
        else if _ : j.1 = i.1 then
          g ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self (p + 1))⟩ * g ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
        else g ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)) +
      ((-1 : K) ^ (p + 1 + 1)) • c (fun j => g ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self (p + 1))⟩) = 0) :
    ∃ b : (Fin p → H) → M, ∀ g : Fin (p + 1) → H,
      act (g ⟨0, Nat.succ_pos p⟩) (b (fun j => g ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)) +
      (∑ i : Fin p, ((-1 : K) ^ (i.1 + 1)) • b (fun j =>
        if _ : j.1 < i.1 then g ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self p)⟩
        else if _ : j.1 = i.1 then
          g ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self p)⟩ * g ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
        else g ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)) +
      ((-1 : K) ^ (p + 1)) • b (fun j => g ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self p)⟩) = c g := by
  let snoc : ∀ {n : ℕ}, (Fin n → H) → H → (Fin (n + 1) → H) :=
    fun {n} g x i => if h : i.1 < n then g ⟨i.1, h⟩ else x
  let s : (Fin p → H) → M := fun g => ∑ k : Fin m, c (snoc g (e k))
  let coeff : K := ((-1 : K) ^ (p + 1)) * m_inv
  refine ⟨fun g => coeff • s g, fun g => ?_⟩
  have hsum0 : ∑ k : Fin m,
      (act ((snoc g (e k)) ⟨0, Nat.succ_pos (p + 1)⟩)
          (c (fun j => snoc g (e k) ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)) +
        (∑ i : Fin (p + 1), ((-1 : K) ^ (i.1 + 1)) • c (fun j =>
          if _ : j.1 < i.1 then snoc g (e k) ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self (p + 1))⟩
          else if _ : j.1 = i.1 then
            snoc g (e k) ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self (p + 1))⟩ *
            snoc g (e k) ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
          else snoc g (e k) ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)) +
        ((-1 : K) ^ (p + 1 + 1)) • c (fun j => snoc g (e k) ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self (p + 1))⟩))
      = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    exact hc (snoc g (e k))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum0
  -- Term 1
  have hT1 : (∑ k : Fin m,
      act ((snoc g (e k)) ⟨0, Nat.succ_pos (p + 1)⟩)
        (c (fun j => snoc g (e k) ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩))) =
      act (g ⟨0, Nat.succ_pos p⟩) (s (fun j => g ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)) := by
    have hpt : ∀ k : Fin m,
        act ((snoc g (e k)) ⟨0, Nat.succ_pos (p + 1)⟩)
          (c (fun j => snoc g (e k) ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)) =
        act (g ⟨0, Nat.succ_pos p⟩) (c (snoc (fun j => g ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) (e k))) := by
      intro k
      have h0 : (snoc g (e k)) ⟨0, Nat.succ_pos (p + 1)⟩ = g ⟨0, Nat.succ_pos p⟩ := by
        dsimp only [snoc]
        simp
      rw [h0]
      congr 2
      funext j
      dsimp only [snoc]
      by_cases hj : j.1 < p
      · have hj' : j.1 + 1 < p + 1 := Nat.succ_lt_succ hj
        simp [hj, hj']
      · have hj' : ¬ (j.1 + 1 < p + 1) := by omega
        simp [hj, hj']
    simp_rw [hpt]
    rw [← map_sum]
  -- Term 2
  have hT2 : (∑ k : Fin m, ∑ i : Fin (p + 1), ((-1 : K) ^ (i.1 + 1)) • c (fun j =>
        if _ : j.1 < i.1 then snoc g (e k) ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self (p + 1))⟩
        else if _ : j.1 = i.1 then
          snoc g (e k) ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self (p + 1))⟩ *
          snoc g (e k) ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
        else snoc g (e k) ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)) =
      (∑ i : Fin p, ((-1 : K) ^ (i.1 + 1)) • s (fun j =>
        if _ : j.1 < i.1 then g ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self p)⟩
        else if _ : j.1 = i.1 then
          g ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self p)⟩ * g ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
        else g ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)) +
      ((-1 : K) ^ (p + 1)) • s (fun j => g ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self p)⟩) := by
    simp_rw [Fin.sum_univ_castSucc]
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [s]
      rw [smul_fin_sum]
      apply Finset.sum_congr rfl
      intro k _
      congr 2
      funext j
      dsimp only [snoc, Fin.castSucc]
      by_cases hlt : j.1 < i.1
      · have hjp : j.1 < p := Nat.lt_trans hlt i.2
        have hjp1 : j.1 < p + 1 := Nat.lt_trans hjp (Nat.lt_succ_self p)
        simp [hlt, hjp, hjp1]
      · by_cases heq : j.1 = i.1
        · have hip1 : i.1 < p + 1 := Nat.lt_trans i.2 (Nat.lt_succ_self p)
          have hisp1 : i.1 + 1 < p + 1 := Nat.succ_lt_succ i.2
          simp [heq, hip1, hisp1]
        · by_cases hjp : j.1 < p
          · have hjsp1 : j.1 + 1 < p + 1 := Nat.succ_lt_succ hjp
            simp [hlt, heq, hjp, hjsp1]
          · have hjsp1 : ¬ (j.1 + 1 < p + 1) := by omega
            simp [hlt, heq, hjp, hjsp1]
    · dsimp only [s, Fin.last]
      rw [smul_fin_sum]
      let eqv : Fin m ≃ Fin m :=
        { toFun := fun k => e.symm (g ⟨p, Nat.lt_succ_self p⟩ * e k)
          invFun := fun k => e.symm ((g ⟨p, Nat.lt_succ_self p⟩)⁻¹ * e k)
          left_inv := fun k => by simp
          right_inv := fun k => by simp }
      refine Fintype.sum_equiv eqv _ _ (fun k => ?_)
      congr 2
      funext j
      dsimp only [snoc, eqv]
      by_cases hjp : j.1 < p
      · have hjp1 : j.1 < p + 1 := Nat.lt_trans hjp (Nat.lt_succ_self p)
        simp [hjp, hjp1]
      · have heq : j.1 = p := by omega
        have hp1 : p < p + 1 := Nat.lt_succ_self p
        simp [heq, hp1]
  -- Term 3
  have hT3 : (∑ k : Fin m,
      ((-1 : K) ^ (p + 1 + 1)) • c (fun j => snoc g (e k) ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self (p + 1))⟩)) =
      ((m : K) * ((-1 : K) ^ (p + 1 + 1))) • c g := by
    have hconst : ∀ k : Fin m,
        ((-1 : K) ^ (p + 1 + 1)) • c (fun j => snoc g (e k) ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self (p + 1))⟩) =
        ((-1 : K) ^ (p + 1 + 1)) • c g := by
      intro k
      congr 2
      funext j
      dsimp only [snoc]
      simp [j.2]
    simp_rw [hconst]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul K, smul_smul]
  rw [hT1, hT2, hT3] at hsum0
  -- Scale hsum0 by coeff = (-1)^(p+1) * m_inv
  have hscaled := congrArg (fun x : M => coeff • x) hsum0
  rw [smul_zero, smul_add, smul_add, smul_add] at hscaled
  have hcoeff_prod : coeff * ((m : K) * ((-1 : K) ^ (p + 1 + 1))) = -1 := by
    dsimp only [coeff]
    have hpow : (-1 : K) ^ (p + 1 + 1) = (-1 : K) ^ (p + 1) * (-1 : K) := pow_succ (-1 : K) (p + 1)
    rw [hpow]
    set a : K := (-1 : K) ^ (p + 1)
    calc (a * m_inv) * ((m : K) * (a * (-1 : K)))
        = a * (m_inv * ((m : K) * (a * (-1 : K)))) := mul_assoc a m_inv _
      _ = a * ((m_inv * (m : K)) * (a * (-1 : K))) := by rw [← mul_assoc m_inv (m : K) (a * (-1 : K))]
      _ = a * (((m : K) * m_inv) * (a * (-1 : K))) := by rw [mul_comm m_inv (m : K)]
      _ = a * (1 * (a * (-1 : K))) := by rw [hm]
      _ = a * (a * (-1 : K)) := by rw [one_mul]
      _ = (a * a) * (-1 : K) := (mul_assoc a a (-1 : K)).symm
      _ = 1 * (-1 : K) := by rw [neg_one_pow_mul_self]
      _ = -1 := one_mul (-1 : K)
  have hlast : coeff • ((m : K) * ((-1 : K) ^ (p + 1 + 1))) • c g = -c g := by
    rw [smul_smul, hcoeff_prod, neg_one_smul]
  rw [hlast] at hscaled
  have hlin : coeff • act (g ⟨0, Nat.succ_pos p⟩) (s (fun j => g ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)) +
      coeff • (∑ i : Fin p, ((-1 : K) ^ (i.1 + 1)) • s (fun j =>
        if _ : j.1 < i.1 then g ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self p)⟩
        else if _ : j.1 = i.1 then
          g ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self p)⟩ * g ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
        else g ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)) +
      coeff • (((-1 : K) ^ (p + 1)) • s (fun j => g ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self p)⟩)) =
      act (g ⟨0, Nat.succ_pos p⟩) (coeff • s (fun j => g ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)) +
      (∑ i : Fin p, ((-1 : K) ^ (i.1 + 1)) • (coeff • s (fun j =>
        if _ : j.1 < i.1 then g ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self p)⟩
        else if _ : j.1 = i.1 then
          g ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self p)⟩ * g ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
        else g ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩))) +
      ((-1 : K) ^ (p + 1)) • (coeff • s (fun j => g ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self p)⟩)) := by
    rw [← map_smul, smul_comm coeff ((-1 : K) ^ (p + 1))]
    congr 2
    rw [smul_fin_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_comm]
  rw [← add_assoc (coeff • act (g ⟨0, Nat.succ_pos p⟩) _), hlin] at hscaled
  exact eq_of_add_neg_eq_zero hscaled

theorem OMA.solution : type_of% @OMA.S_mo_510071.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Finite-group cohomology vanishes in all positive degrees
    intro H K M _ _ _ _ m e m_inv hm act _ _ p
    dsimp only
    intro c hc
    exact finite_group_cohomology_vanishing H K M m e m_inv hm act p c hc
  · -- Part 2: Profinite continuous cohomology vanishes in all positive degrees
    intro G H K M _ _ _ _ _ m e m_inv hm π hπ_mul actH _ _ p
    dsimp only
    intro c cH hc_fac hπ_surj hc_cocyc
    have hcH : ∀ gH : Fin (p + 2) → H,
        actH (gH ⟨0, Nat.succ_pos (p + 1)⟩) (cH (fun j => gH ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)) +
        (∑ i : Fin (p + 1), ((-1 : K) ^ (i.1 + 1)) • cH (fun j =>
          if _ : j.1 < i.1 then gH ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self (p + 1))⟩
          else if _ : j.1 = i.1 then
            gH ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self (p + 1))⟩ * gH ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
          else gH ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)) +
        ((-1 : K) ^ (p + 1 + 1)) • cH (fun j => gH ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self (p + 1))⟩) = 0 := by
      intro gH
      obtain ⟨g, hg⟩ := lift_fin_tuple π hπ_surj (p + 2) gH
      have h0 := hc_cocyc g
      rw [hc_fac, hc_fac] at h0
      have h1 : ∀ i : Fin (p + 1),
          c (fun j =>
            if _ : j.1 < i.1 then g ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self (p + 1))⟩
            else if _ : j.1 = i.1 then
              g ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self (p + 1))⟩ * g ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
            else g ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) =
          cH (fun j =>
            if _ : j.1 < i.1 then gH ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self (p + 1))⟩
            else if _ : j.1 = i.1 then
              gH ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self (p + 1))⟩ * gH ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
            else gH ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) := by
        intro i
        rw [hc_fac]
        congr 1
        funext j
        split_ifs
        · exact hg _
        · rw [hπ_mul, hg, hg]
        · exact hg _
      simp_rw [h1, hg] at h0
      exact h0
    obtain ⟨bH, hbH⟩ := finite_group_cohomology_vanishing H K M m e m_inv hm actH p cH hcH
    refine ⟨fun g => bH (fun j => π (g j)), bH, fun g => rfl, fun g => ?_⟩
    rw [hc_fac]
    have hmerge : ∀ i : Fin p,
        bH (fun j => π (
          if _ : j.1 < i.1 then g ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self p)⟩
          else if _ : j.1 = i.1 then
            g ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self p)⟩ * g ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
          else g ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)) =
        bH (fun j =>
          if _ : j.1 < i.1 then π (g ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self p)⟩)
          else if _ : j.1 = i.1 then
            π (g ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self p)⟩) * π (g ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
          else π (g ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)) := by
      intro i
      congr 1
      funext j
      split_ifs
      · rfl
      · exact hπ_mul _ _
      · rfl
    simp_rw [hmerge]
    exact hbH (fun j => π (g j))
  · -- Part 3: E₂-collapse of the Borel Serre spectral sequence
    intro E _ d step hprop hstep hE2
    have hvan : ∀ r p q, 2 ≤ r → 1 ≤ p → ∀ x : E r p q, x = 0 := by
      intro r p q hr hp
      obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
      induction k with
      | zero => exact hE2 p q hp
      | succ k ih =>
        exact hprop (k + 2) p q (by omega) (ih (by omega))
    have hd0 : ∀ r p q, 2 ≤ r → ∀ x : E r p q, d r p q x = 0 := by
      intro r p q hr x
      exact hvan r (p + r) (q - (r - 1)) hr (by omega) (d r p q x)
    refine ⟨hvan, hd0, ?_⟩
    intro r q hr
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
    induction k with
    | zero =>
      exact ⟨AddMonoidHom.id (E 2 0 q), fun _ hx => hx, fun y => ⟨y, rfl⟩⟩
    | succ k ih =>
      obtain ⟨f, hf_inj, hf_surj⟩ := ih (by omega)
      have hsr := hstep (k + 2) q (by omega) (hd0 (k + 2) 0 q (by omega))
      refine ⟨(step (k + 2) q (by omega) (hd0 (k + 2) 0 q (by omega))).comp f, ?_, ?_⟩
      · intro x hx
        exact hf_inj x (hsr.1 (f x) hx)
      · intro y
        obtain ⟨u, hu⟩ := hsr.2 y
        obtain ⟨x, hx⟩ := hf_surj u
        exact ⟨x, by change step (k + 2) q (by omega) (hd0 (k + 2) 0 q (by omega)) (f x) = y; rw [hx, hu]⟩
  · -- Part 4: Continuous homomorphism into torsion-free M vanishes
    intro G H M _ _ _ m hm e π φ φH hπ_mul hφ_fac hφ_mul hπ_surj htors g
    have hφH_mul : ∀ h₁ h₂ : H, φH (h₁ * h₂) = φH h₁ + φH h₂ := by
      intro h₁ h₂
      obtain ⟨g₁, rfl⟩ := hπ_surj h₁
      obtain ⟨g₂, rfl⟩ := hπ_surj h₂
      rw [← hπ_mul, ← hφ_fac, hφ_mul, hφ_fac, hφ_fac]
    have hsum_eq : ∑ k : Fin m, φH (π g * e k) = ∑ k : Fin m, φH (e k) := by
      let eqv : Fin m ≃ Fin m :=
        { toFun := fun k => e.symm (π g * e k)
          invFun := fun k => e.symm ((π g)⁻¹ * e k)
          left_inv := fun k => by simp
          right_inv := fun k => by simp }
      refine Fintype.sum_equiv eqv _ _ (fun k => ?_)
      simp [eqv]
    have hsum_add : ∑ k : Fin m, φH (π g * e k) = m • φH (π g) + ∑ k : Fin m, φH (e k) := by
      simp_rw [hφH_mul]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hm_zero : m • φH (π g) = 0 := by
      have h := hsum_add.symm.trans hsum_eq
      have h' : m • φH (π g) + ∑ k : Fin m, φH (e k) = 0 + ∑ k : Fin m, φH (e k) := by
        rw [zero_add]
        exact h
      exact add_right_cancel h'
    rw [hφ_fac]
    exact htors m (φH (π g)) hm hm_zero
