import OMAStatements.S_mo_273759
import Mathlib

-- Problem: mo-273759
-- Upstream: https://mathoverflow.net/questions/273759
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_273759

open OMA.S_mo_273759

private theorem divisor_after_erase {g n : ℕ} (C : CyclicOrbifoldCover g n)
    (hh : C.h = 0) (i : Fin C.k) {d : ℕ} (hdn : d ∣ n)
    (hd : ∀ j, j ≠ i → d ∣ n / C.m j) : d ∣ 1 := by
  have ha (j : Fin C.k) (hj : j ≠ i) : d ∣ C.a j := by
    have hg := Nat.gcd_dvd_left (C.a j) n
    rw [C.ha_gcd j] at hg
    exact (hd j hj).trans hg
  have hsum : d ∣ ∑ j ∈ Finset.univ.erase i, C.a j :=
    Finset.dvd_sum fun j hj => ha j (Finset.mem_erase.mp hj).1
  -- The monodromy sum forces divisibility at the omitted index as well.
  have hall (j : Fin C.k) : d ∣ C.a j := by
    by_cases hji : j = i
    · subst j
      apply (Nat.dvd_add_iff_right hsum).mpr
      rw [Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      exact hdn.trans C.ha_sum
    · exact ha j hji
  obtain ⟨c, hc⟩ := C.ha_gen hh
  have hsumInt : (d : ℤ) ∣ ∑ j, c j * (C.a j : ℤ) :=
    Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (hall j)) _
  have hsub := (Int.natCast_dvd_natCast.mpr hdn).trans hc
  have hone : (d : ℤ) ∣ (1 : ℤ) := by
    simpa only [sub_sub_cancel] using dvd_sub hsumInt hsub
  exact Int.natCast_dvd_natCast.mp (show (d : ℤ) ∣ ((1 : ℕ) : ℤ) from hone)

private theorem pair_coprime {a b : ℕ} (h : ∀ d, d ∣ a → d ∣ b → d ∣ 1) :
    a.Coprime b :=
  Nat.dvd_one.mp (h _ (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b))

private theorem product_bound {x y z : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hz : 1 ≤ z) :
    2 * (x + y + z) ≤ x * y * z + 6 := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hx
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hy
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hz
  nlinarith only [Nat.zero_le c, Nat.zero_le (a * b), Nat.zero_le (a * c),
    Nat.zero_le (b * c), Nat.zero_le (a * b * c)]

private theorem triangle_bound {n k : ℕ} (hk : k = 3) (hn : 0 < n)
    (x : Fin k → ℕ) (hpos : ∀ i, 1 ≤ x i) (hdvd : ∀ i, x i ∣ n)
    (htwo : ∀ i, 2 * x i ≤ n)
    (homit : ∀ i d, d ∣ n → (∀ j, j ≠ i → d ∣ x j) → d ∣ 1) :
    2 * (∑ i, x i) ≤ n + 6 := by
  subst k
  have h01 : (x 0).Coprime (x 1) := by
    apply pair_coprime
    intro d h0 h1
    apply homit 2 d (h0.trans (hdvd 0))
    intro j hj
    fin_cases j <;> first | exact h0 | exact h1 | exact (hj rfl).elim
  have h02 : (x 0).Coprime (x 2) := by
    apply pair_coprime
    intro d h0 h2
    apply homit 1 d (h0.trans (hdvd 0))
    intro j hj
    fin_cases j <;> first | exact h0 | exact h2 | exact (hj rfl).elim
  have h12 : (x 1).Coprime (x 2) := by
    apply pair_coprime
    intro d h1 h2
    apply homit 0 d (h1.trans (hdvd 1))
    intro j hj
    fin_cases j <;> first | exact h1 | exact h2 | exact (hj rfl).elim
  -- Pairwise coprimality makes the product a divisor of the cover degree.
  have hp : x 0 * x 1 * x 2 ≤ n :=
    Nat.le_of_dvd hn ((h02.mul_left h12).mul_dvd_of_dvd_of_dvd
      (h01.mul_dvd_of_dvd_of_dvd (hdvd 0) (hdvd 1)) (hdvd 2))
  rw [Fin.sum_univ_three]
  by_cases h0 : 2 ≤ x 0 <;> by_cases h1 : 2 ≤ x 1 <;> by_cases h2 : 2 ≤ x 2
  all_goals
    first
    | have hb := product_bound h0 h1 (hpos 2)
      omega
    | have hb : 2 * (x 0 + x 1 + x 2) ≤ x 0 * x 1 * x 2 + 6 := by
        simpa [add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm, mul_comm] using
          product_bound h0 h2 (hpos 1)
      omega
    | have hb : 2 * (x 0 + x 1 + x 2) ≤ x 0 * x 1 * x 2 + 6 := by
        simpa [add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm, mul_comm] using
          product_bound h1 h2 (hpos 0)
      omega
    | have := hpos 0
      have := hpos 1
      have := hpos 2
      have := htwo 0
      have := htwo 1
      have := htwo 2
      omega

private theorem sum_scale_bound {ι : Type*} (s : Finset ι) (x : ι → ℕ) (r b : ℕ)
    (h : ∀ i ∈ s, r * x i ≤ b) : r * (∑ i ∈ s, x i) ≤ s.card * b := by
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum h).trans_eq (Finset.sum_const_nat fun _ _ => rfl)

private theorem quadrilateral_bound {n k : ℕ} (hk : k = 4) (hn : 8 ≤ n)
    (x : Fin k → ℕ) (hdvd : ∀ i, x i ∣ n) (htwo : ∀ i, 2 * x i ≤ n)
    (hsmall : ∀ i, n = 2 * x i ∨ 3 * x i ≤ n)
    (homit : ∀ i d, d ∣ n → (∀ j, j ≠ i → d ∣ x j) → d ∣ 1) :
    2 * (∑ i, x i) ≤ 3 * n := by
  subst k
  by_cases hpair : ∃ i j, i ≠ j ∧ n = 2 * x i ∧ n = 2 * x j
  · obtain ⟨i, j, hij, hi, hj⟩ := hpair
    -- The two equal half-degree terms force each remaining term to divide 2.
    have hrest (l : Fin 4) (hli : l ≠ i) (hlj : l ≠ j) : x l ≤ 2 := by
      have hcard : ({i, j, l} : Finset (Fin 4)).card < (Finset.univ : Finset (Fin 4)).card := by
        simp [Finset.card_insert_of_notMem, hij, Ne.symm hli, Ne.symm hlj]
      obtain ⟨r, _, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      have hcop : (x l).Coprime (x i) := by
        apply pair_coprime
        intro d hdl hdi
        apply homit r d (hdl.trans (hdvd l))
        intro t htr
        have hmem : t ∈ ({i, j, l} : Finset (Fin 4)) := by
          by_contra ht
          have hcard' : ({t, i, j, l} : Finset (Fin 4)).card = 4 := by
            rw [Finset.card_insert_of_notMem ht]
            simp [Finset.card_insert_of_notMem, hij, Ne.symm hli, Ne.symm hlj]
          have hr' : r ∉ ({t, i, j, l} : Finset (Fin 4)) := by
            simpa only [Finset.mem_insert, not_or] using And.intro (Ne.symm htr) hr
          have hle := Finset.card_le_card (Finset.subset_univ (insert r ({t, i, j, l} : Finset (Fin 4))))
          rw [Finset.card_insert_of_notMem hr', hcard'] at hle
          simp at hle
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with ht | ht | ht
        · simpa only [ht] using hdi
        · simpa only [ht, show x j = x i by omega] using hdi
        · simpa only [ht] using hdl
      have hd := hdvd l
      rw [hi, Nat.mul_comm] at hd
      exact Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_left hd)
    have hji : j ∈ (Finset.univ : Finset (Fin 4)).erase i :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
    have hrem := sum_scale_bound (((Finset.univ : Finset (Fin 4)).erase i).erase j) x 1 2
      (fun l hl => by
        simpa using hrest l (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
          (Finset.mem_erase.mp hl).1)
    rw [Finset.card_erase_of_mem hji, Finset.card_erase_of_mem (Finset.mem_univ i)] at hrem
    simp at hrem
    have hsi := Finset.sum_erase_add Finset.univ x (Finset.mem_univ i)
    have hsj := Finset.sum_erase_add (Finset.univ.erase i) x hji
    omega
  · obtain ⟨i, hi⟩ : ∃ i : Fin 4, ∀ j, j ≠ i → 3 * x j ≤ n := by
      by_cases hhalf : ∃ i, n = 2 * x i
      · obtain ⟨i, hi⟩ := hhalf
        refine ⟨i, fun j hji => (hsmall j).resolve_left ?_⟩
        exact fun hj => hpair ⟨i, j, hji.symm, hi, hj⟩
      · exact ⟨0, fun j _ => (hsmall j).resolve_left (fun hj => hhalf ⟨j, hj⟩)⟩
    have hrem := sum_scale_bound (Finset.univ.erase i) x 3 n
      (fun j hj => hi j (Finset.mem_erase.mp hj).1)
    rw [Finset.card_erase_of_mem (Finset.mem_univ i)] at hrem
    simp only [Finset.card_univ, Fintype.card_fin, Nat.reduceSub] at hrem
    have hsi := Finset.sum_erase_add Finset.univ x (Finset.mem_univ i)
    have hx := htwo i
    omega

theorem upper_bound (g n : ℕ) (hg : 2 ≤ g) (hn : 1 ≤ n) (C : CyclicOrbifoldCover g n) :
    n ≤ 4 * g + 2 := by
  let x (i : Fin C.k) := n / C.m i
  have hx (i) : x i * C.m i = n := Nat.div_mul_cancel (C.hm_dvd i)
  have htwo (i) : 2 * x i ≤ n := by
    rw [Nat.mul_comm, ← hx i]
    exact Nat.mul_le_mul_left _ (C.hm_ge i)
  have hsum := sum_scale_bound Finset.univ x 2 n (fun i _ => htwo i)
  simp only [Finset.card_univ, Fintype.card_fin] at hsum
  have hr : 2 * g + 2 * n + ∑ i, x i = 2 + 2 * (n * C.h) + C.k * n := by
    simpa only [Nat.mul_assoc, Nat.mul_comm n C.k] using C.hrh
  by_cases hh : C.h = 0
  · simp only [hh, Nat.mul_zero, Nat.add_zero] at hr
    by_cases hk : 5 ≤ C.k
    · have hkn := Nat.mul_le_mul_right n hk
      omega
    have hk' : 3 ≤ C.k := by
      by_contra! h
      have hkn := Nat.mul_le_mul_right n (show C.k ≤ 2 by omega)
      omega
    have hdvd (i) : x i ∣ n := ⟨C.m i, (hx i).symm⟩
    have homit i d (hdn : d ∣ n) (hd : ∀ j, j ≠ i → d ∣ x j) : d ∣ 1 :=
      divisor_after_erase C hh i hdn hd
    rcases (show C.k = 3 ∨ C.k = 4 by omega) with hk₃ | hk₄
    · have hpos (i) : 1 ≤ x i := Nat.div_pos (Nat.le_of_dvd hn (C.hm_dvd i))
        (by have := C.hm_ge i; omega)
      have := triangle_bound hk₃ hn x hpos hdvd htwo homit
      have hkn : C.k * n = 3 * n := congrArg (fun k : ℕ => k * n) hk₃
      omega
    · by_contra! h
      have hsmall (i) : n = 2 * x i ∨ 3 * x i ≤ n := by
        by_cases hm : C.m i = 2
        · left
          simpa [hm, Nat.mul_comm] using (hx i).symm
        · right
          rw [Nat.mul_comm, ← hx i]
          exact Nat.mul_le_mul_left _ (by have := C.hm_ge i; omega)
      have := quadrilateral_bound hk₄ (by omega) x hdvd htwo hsmall homit
      have hkn : C.k * n = 4 * n := congrArg (fun k : ℕ => k * n) hk₄
      omega
  · have hh' : n ≤ n * C.h := by
      simpa using Nat.mul_le_mul_left n (show 1 ≤ C.h by omega)
    by_cases hk : C.k = 0
    · have hkn : C.k * n = 0 := by
        simpa only [Nat.zero_mul] using congrArg (fun k : ℕ => k * n) hk
      by_cases hh₁ : C.h = 1
      · simp only [hh₁, Nat.mul_one] at hr
        omega
      · have hhn := Nat.mul_le_mul_left n (show 2 ≤ C.h by omega)
        rw [Nat.mul_comm n 2] at hhn
        omega
    · have hkn : n ≤ C.k * n := by
        simpa using Nat.mul_le_mul_right n (show 1 ≤ C.k by omega)
      omega

theorem sharp (g : ℕ) (hg : 2 ≤ g) : Nonempty (CyclicOrbifoldCover g (4 * g + 2)) := by
  have hn : 4 * g + 2 = 2 * (2 * g + 1) := by omega
  have hd₂ : (4 * g + 2) / 2 = 2 * g + 1 := by omega
  have hd₃ : (4 * g + 2) / (2 * g + 1) = 2 := by
    rw [hn, Nat.mul_div_cancel _ (by omega)]
  have hdₙ : (4 * g + 2) / (4 * g + 2) = 1 := Nat.div_self (by omega)
  have hgcd : Nat.gcd (2 * g) (4 * g + 2) = 2 := by
    rw [hn, Nat.gcd_mul_left, show 2 * g + 1 = 1 + 2 * g by omega,
      Nat.gcd_add_mul_right_right, Nat.gcd_one_right, Nat.mul_one]
  refine ⟨{
    h := 0
    k := 3
    m := ![2, 2 * g + 1, 4 * g + 2]
    a := ![2 * g + 1, 2 * g, 1]
    hm_ge := ?_
    hm_dvd := ?_
    ha_gcd := ?_
    ha_sum := ?_
    ha_gen := ?_
    hrh := ?_ }⟩
  · intro i
    fin_cases i
    · exact le_rfl
    · change 2 ≤ 2 * g + 1
      omega
    · change 2 ≤ 4 * g + 2
      omega
  · intro i
    fin_cases i
    · exact ⟨2 * g + 1, hn⟩
    · change (2 * g + 1) ∣ (4 * g + 2)
      exact ⟨2, by omega⟩
    · exact dvd_refl _
  · intro i
    fin_cases i
    · change Nat.gcd (2 * g + 1) (4 * g + 2) = (4 * g + 2) / 2
      rw [hd₂]
      exact Nat.gcd_eq_left_iff_dvd.mpr ⟨2, by omega⟩
    · change Nat.gcd (2 * g) (4 * g + 2) = (4 * g + 2) / (2 * g + 1)
      rw [hd₃, hgcd]
    · change Nat.gcd 1 (4 * g + 2) = (4 * g + 2) / (4 * g + 2)
      rw [hdₙ, Nat.gcd_one_left]
  · rw [Fin.sum_univ_three]
    change (4 * g + 2) ∣ (2 * g + 1) + 2 * g + 1
    exact ⟨1, by omega⟩
  · intro _
    refine ⟨![0, 0, 1], ?_⟩
    simp [Fin.sum_univ_three]
  · rw [Fin.sum_univ_three]
    change 2 * g + 2 * (4 * g + 2) +
      ((4 * g + 2) / 2 + (4 * g + 2) / (2 * g + 1) + (4 * g + 2) / (4 * g + 2)) =
      2 + 2 * (4 * g + 2) * 0 + (4 * g + 2) * 3
    rw [hd₂, hd₃, hdₙ]
    omega

theorem rotation {K : Type} [Field K] [CharZero K] (c s v₁ v₂ : K)
    (hr : IsRotationMatrix c s) (hv : v₁ ≠ 0 ∨ v₂ ≠ 0)
    (hf : FixesTangentVector c s v₁ v₂) : c = 1 ∧ s = 0 := by
  change c * c + s * s = 1 at hr
  obtain ⟨h₁, h₂⟩ := hf
  have h₁' : (2 - 2 * c) * v₁ = 0 := by
    linear_combination (c - 1) * h₁ + s * h₂ - v₁ * hr
  have h₂' : (2 - 2 * c) * v₂ = 0 := by
    linear_combination (c - 1) * h₂ - s * h₁ - v₂ * hr
  have hc' : 2 - 2 * c = 0 := by
    rcases hv with hv₁ | hv₂
    · exact (mul_eq_zero.mp h₁').resolve_right hv₁
    · exact (mul_eq_zero.mp h₂').resolve_right hv₂
  have hc : c = 1 := by linear_combination - (1 / 2 : K) * hc'
  subst c
  simp at hr
  exact ⟨rfl, hr⟩

theorem power_lifts {G H : Type} [Group G] [Group H] (φ : G →* H)
    (hk : ∀ (x : G) (n : ℕ), φ x = 1 → 1 ≤ n → x ^ n = 1 → x = 1)
    {x : G} {m n : ℕ} (hm : 1 ≤ m) (hx : x ^ m = 1) (hφ : (φ x) ^ n = 1) :
    x ^ n = 1 := by
  apply hk (x ^ n) m
  · simpa only [map_pow] using hφ
  · exact hm
  · rw [← pow_mul, Nat.mul_comm n m, pow_mul, hx, one_pow]

end OMA.Aux_mo_273759

theorem OMA.solution : type_of% @OMA.S_mo_273759.main := by
  refine ⟨OMA.Aux_mo_273759.upper_bound, OMA.Aux_mo_273759.sharp,
    OMA.Aux_mo_273759.rotation, ?_⟩
  intro G H _ _ φ hk
  constructor
  · intro x hx n _
    obtain ⟨m, hm, hx⟩ := hx
    constructor
    · intro h
      simpa only [map_pow, map_one] using congrArg φ h
    · exact OMA.Aux_mo_273759.power_lifts φ hk hm hx
  · intro hH x n hn hx
    apply hk x n _ hn hx
    apply hH (φ x) n hn
    simpa only [map_pow, map_one] using congrArg φ hx
