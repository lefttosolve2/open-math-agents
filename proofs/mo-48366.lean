import OMAStatements.S_mo_48366
import Mathlib

open OMA.S_mo_48366 in
theorem OMA.maxp (m n : ℕ) (u : ℤ → ℤ → ℝ) (h : IsSol m n 0 0 0 0 u) :
    ∀ i j : ℤ, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ n → u i j ≤ 0 := by
  obtain ⟨hD, hN, hI⟩ := h
  intro i1 j1 hi1 hi1' hj1 hj1'
  by_contra hneg
  have hpos : 0 < u i1 j1 := lt_of_not_ge hneg
  have hmem : ∀ i j : ℤ, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ n →
      (i, j) ∈ Finset.Icc 1 (m:ℤ) ×ˢ Finset.Icc 1 (n:ℤ) := by
    intro i j h1 h2 h3 h4
    simp only [Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨h1, h2⟩, h3, h4⟩
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image (Finset.Icc 1 (m:ℤ) ×ˢ Finset.Icc 1 (n:ℤ))
    (fun p => u p.1 p.2) ⟨(i1, j1), hmem i1 j1 hi1 hi1' hj1 hj1'⟩
  obtain ⟨p1, p2⟩ := p
  simp only [Finset.mem_product, Finset.mem_Icc] at hp
  obtain ⟨⟨hp1, hp1'⟩, hp2, hp2'⟩ := hp
  have hMpos : 0 < u p1 p2 := lt_of_lt_of_le hpos (hmax (i1, j1) (hmem i1 j1 hi1 hi1' hj1 hj1'))
  have hin : ∀ i j : ℤ, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ n → u i j ≤ u p1 p2 :=
    fun i j h1 h2 h3 h4 => hmax (i, j) (hmem i j h1 h2 h3 h4)
  have hb : ∀ i j : ℤ, 0 ≤ i → i ≤ m + 1 → 0 ≤ j → j ≤ n + 1 →
      (1 ≤ i ∧ i ≤ m ∨ 1 ≤ j ∧ j ≤ n) → u i j ≤ u p1 p2 := by
    intro i j h1 h2 h3 h4 h5
    by_cases hi : 1 ≤ i ∧ i ≤ m
    · by_cases hj : 1 ≤ j ∧ j ≤ n
      · exact hin i j hi.1 hi.2 hj.1 hj.2
      · have hj' : j = 0 ∨ j = n + 1 := by omega
        have hN' := hN i hi.1 hi.2
        simp only [Pi.zero_apply] at hN'
        rcases hj' with rfl | rfl
        · have := hin i 1 hi.1 hi.2 (by omega) (by omega)
          linarith [hN'.1]
        · have := hin i n hi.1 hi.2 (by omega) (by omega)
          linarith [hN'.2]
    · have hj : 1 ≤ j ∧ j ≤ n := by omega
      have hi' : i = 0 ∨ i = m + 1 := by omega
      have hD' := hD j hj.1 hj.2
      simp only [Pi.zero_apply] at hD'
      rcases hi' with rfl | rfl
      · linarith [hD'.1]
      · linarith [hD'.2]
  have key : ∀ k : ℕ, (k:ℤ) ≤ p1 → u (p1 - k) p2 = u p1 p2 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      push_cast at hk
      have ih' := ih (by omega)
      have e := hI (p1 - k) p2 (by omega) (by omega) hp2 hp2'
      have b1 := hb (p1 - k - 1) p2 (by omega) (by omega) (by omega) (by omega) (Or.inr ⟨hp2, hp2'⟩)
      have b2 := hb (p1 - k + 1) p2 (by omega) (by omega) (by omega) (by omega) (Or.inr ⟨hp2, hp2'⟩)
      have b3 := hb (p1 - k) (p2 - 1) (by omega) (by omega) (by omega) (by omega)
        (Or.inl ⟨by omega, by omega⟩)
      have b4 := hb (p1 - k) (p2 + 1) (by omega) (by omega) (by omega) (by omega)
        (Or.inl ⟨by omega, by omega⟩)
      have e2 : p1 - ((k + 1 : ℕ) : ℤ) = p1 - k - 1 := by push_cast; ring
      rw [e2]
      linarith
  have h0 := key p1.toNat (by omega)
  have e3 : p1 - (p1.toNat : ℤ) = 0 := by omega
  rw [e3] at h0
  have hD' := hD p2 hp2 hp2'
  simp only [Pi.zero_apply] at hD'
  linarith [hD'.1]

open OMA.S_mo_48366 in
theorem OMA.uniq (m n : ℕ) (a b c d : ℤ → ℝ) (u v : ℤ → ℤ → ℝ) (hu : IsSol m n a b c d u)
    (hv : IsSol m n a b c d v) :
    ∀ i j : ℤ, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ n → u i j ≤ v i j := by
  have hs : IsSol m n 0 0 0 0 (fun i j => u i j - v i j) := by
    obtain ⟨h1, h2, h3⟩ := hu
    obtain ⟨g1, g2, g3⟩ := hv
    refine ⟨fun j hj hj' => ?_, fun i hi hi' => ?_, fun i j hi hi' hj hj' => ?_⟩
    · have x := h1 j hj hj'
      have y := g1 j hj hj'
      simp only [Pi.zero_apply]
      constructor <;> linarith [x.1, x.2, y.1, y.2]
    · have x := h2 i hi hi'
      have y := g2 i hi hi'
      simp only [Pi.zero_apply]
      constructor <;> linarith [x.1, x.2, y.1, y.2]
    · have x := h3 i j hi hi' hj hj'
      have y := g3 i j hi hi' hj hj'
      simp only
      linarith
  intro i j h1 h2 h3 h4
  have x : u i j - v i j ≤ 0 := OMA.maxp m n _ hs i j h1 h2 h3 h4
  linarith

noncomputable abbrev OMA.Dm (m n : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc 0 ((m:ℤ) + 1) ×ˢ Finset.Icc 0 ((n:ℤ) + 1)

noncomputable def OMA.ext (m n : ℕ) (w : OMA.Dm m n → ℝ) (i j : ℤ) : ℝ :=
  if h : (i, j) ∈ OMA.Dm m n then w ⟨(i, j), h⟩ else 0

noncomputable def OMA.resid (m n : ℕ) (u : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  if i = 0 ∨ i = m + 1 then u i j
  else if j = 0 then u i 0 - u i 1
  else if j = n + 1 then u i (n + 1) - u i n
  else u (i - 1) j + u (i + 1) j + u i (j - 1) + u i (j + 1) - 4 * u i j

noncomputable def OMA.Psi (m n : ℕ) : (OMA.Dm m n → ℝ) →ₗ[ℝ] (OMA.Dm m n → ℝ) where
  toFun w := fun p => OMA.resid m n (OMA.ext m n w) p.1.1 p.1.2
  map_add' w w' := by
    funext p
    have e : ∀ i j, OMA.ext m n (w + w') i j = OMA.ext m n w i j + OMA.ext m n w' i j := by
      intro i j
      unfold OMA.ext
      split_ifs <;> simp
    simp only [OMA.resid, e, Pi.add_apply]
    split_ifs <;> ring
  map_smul' r w := by
    funext p
    have e : ∀ i j, OMA.ext m n (r • w) i j = r * OMA.ext m n w i j := by
      intro i j
      unfold OMA.ext
      split_ifs <;> simp
    simp only [OMA.resid, e, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

theorem OMA.mem_Dm (m n : ℕ) (i j : ℤ) (h1 : 0 ≤ i) (h2 : i ≤ m + 1) (h3 : 0 ≤ j)
    (h4 : j ≤ n + 1) : (i, j) ∈ OMA.Dm m n := by
  simp only [OMA.Dm, Finset.mem_product, Finset.mem_Icc]
  exact ⟨⟨h1, h2⟩, h3, h4⟩

open OMA.S_mo_48366 in
theorem OMA.sol_of_resid (m n : ℕ) (a b c d : ℤ → ℝ) (u : ℤ → ℤ → ℝ)
    (hres : ∀ i j : ℤ, 0 ≤ i → i ≤ m + 1 → 0 ≤ j → j ≤ n + 1 →
      OMA.resid m n u i j = (if i = 0 then a j else if i = m + 1 then b j else
        if j = 0 then c i else if j = n + 1 then d i else 0)) :
    IsSol m n a b c d u := by
  refine ⟨fun j hj hj' => ?_, fun i hi hi' => ?_, fun i j hi hi' hj hj' => ?_⟩
  · have h0 := hres 0 j (by omega) (by omega) (by omega) (by omega)
    have h1 := hres (m + 1) j (by omega) (by omega) (by omega) (by omega)
    rw [OMA.resid, if_pos (Or.inl rfl), if_pos rfl] at h0
    rw [OMA.resid, if_pos (Or.inr rfl), if_neg (by omega), if_pos rfl] at h1
    exact ⟨h0, h1⟩
  · have h0 := hres i 0 (by omega) (by omega) (by omega) (by omega)
    have h1 := hres i (n + 1) (by omega) (by omega) (by omega) (by omega)
    rw [OMA.resid, if_neg (by omega), if_pos rfl, if_neg (by omega), if_neg (by omega),
      if_pos rfl] at h0
    rw [OMA.resid, if_neg (by omega), if_neg (by omega), if_pos rfl, if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_pos rfl] at h1
    exact ⟨h0, h1⟩
  · have h0 := hres i j (by omega) (by omega) (by omega) (by omega)
    rw [OMA.resid, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega)] at h0
    linarith

open OMA.S_mo_48366 in
theorem OMA.Psi_inj (m n : ℕ) (hn : 1 ≤ n) : Function.Injective (OMA.Psi m n) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  have hres : ∀ i j : ℤ, 0 ≤ i → i ≤ m + 1 → 0 ≤ j → j ≤ n + 1 →
      OMA.resid m n (OMA.ext m n w) i j = 0 := by
    intro i j h1 h2 h3 h4
    exact congrFun hw ⟨(i, j), OMA.mem_Dm m n i j h1 h2 h3 h4⟩
  have hsol : IsSol m n 0 0 0 0 (OMA.ext m n w) := by
    apply OMA.sol_of_resid
    intro i j h1 h2 h3 h4
    rw [hres i j h1 h2 h3 h4]
    simp
  have hzero : IsSol m n 0 0 0 0 (fun _ _ => (0:ℝ)) := by
    refine ⟨fun j _ _ => ?_, fun i _ _ => ?_, fun i j _ _ _ _ => ?_⟩ <;> simp
  have hint : ∀ i j : ℤ, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ n → OMA.ext m n w i j = 0 := by
    intro i j h1 h2 h3 h4
    have x : OMA.ext m n w i j ≤ 0 := OMA.uniq m n 0 0 0 0 _ _ hsol hzero i j h1 h2 h3 h4
    have y : 0 ≤ OMA.ext m n w i j := OMA.uniq m n 0 0 0 0 _ _ hzero hsol i j h1 h2 h3 h4
    linarith
  funext p
  obtain ⟨⟨i, j⟩, hp⟩ := p
  have hp' := hp
  simp only [OMA.Dm, Finset.mem_product, Finset.mem_Icc] at hp'
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp'
  have hz : OMA.ext m n w i j = 0 := by
    have hr := hres i j h1 h2 h3 h4
    by_cases hi : i = 0 ∨ i = m + 1
    · rw [OMA.resid, if_pos hi] at hr
      exact hr
    · by_cases hj0 : j = 0
      · subst hj0
        rw [OMA.resid, if_neg hi, if_pos rfl] at hr
        have := hint i 1 (by omega) (by omega) (by omega) (by omega)
        linarith
      · by_cases hj1 : j = n + 1
        · subst hj1
          rw [OMA.resid, if_neg hi, if_neg hj0, if_pos rfl] at hr
          have := hint i n (by omega) (by omega) (by omega) (by omega)
          linarith
        · exact hint i j (by omega) (by omega) (by omega) (by omega)
  simpa [OMA.ext, hp] using hz

theorem OMA.solution : type_of% @OMA.S_mo_48366.main := by
  intro m n hm hn a b c d
  have hsurj : Function.Surjective (OMA.Psi m n) :=
    LinearMap.surjective_of_injective (OMA.Psi_inj m n hn)
  obtain ⟨w, hw⟩ := hsurj (fun p => if p.1.1 = 0 then a p.1.2 else if p.1.1 = m + 1 then b p.1.2
    else if p.1.2 = 0 then c p.1.1 else if p.1.2 = n + 1 then d p.1.1 else 0)
  have hu : OMA.S_mo_48366.IsSol m n a b c d (OMA.ext m n w) := by
    apply OMA.sol_of_resid
    intro i j h1 h2 h3 h4
    exact congrFun hw ⟨(i, j), OMA.mem_Dm m n i j h1 h2 h3 h4⟩
  refine ⟨OMA.ext m n w, hu, ?_⟩
  intro v hv
  have hin : ∀ i j : ℤ, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ n → v i j = OMA.ext m n w i j := by
    intro i j h1 h2 h3 h4
    have x := OMA.uniq m n a b c d _ _ hu hv i j h1 h2 h3 h4
    have y := OMA.uniq m n a b c d _ _ hv hu i j h1 h2 h3 h4
    linarith
  intro i j hi hi' hj hj' hor
  by_cases hint : 1 ≤ i ∧ i ≤ m
  · by_cases hjn : 1 ≤ j ∧ j ≤ n
    · exact hin i j hint.1 hint.2 hjn.1 hjn.2
    · have hj2 : j = 0 ∨ j = n + 1 := by omega
      have x := hv.2.1 i hint.1 hint.2
      have y := hu.2.1 i hint.1 hint.2
      rcases hj2 with rfl | rfl
      · have z := hin i 1 hint.1 hint.2 (by omega) (by omega)
        linarith [x.1, y.1]
      · have z := hin i n hint.1 hint.2 (by omega) (by omega)
        linarith [x.2, y.2]
  · have hjn : 1 ≤ j ∧ j ≤ n := by omega
    have hi2 : i = 0 ∨ i = m + 1 := by omega
    rcases hi2 with rfl | rfl
    · rw [(hv.1 j hjn.1 hjn.2).1, (hu.1 j hjn.1 hjn.2).1]
    · rw [(hv.1 j hjn.1 hjn.2).2, (hu.1 j hjn.1 hjn.2).2]
