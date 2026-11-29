import OMAStatements.S_oeis_a039924

-- Problem: A039924, Beck's conjecture that the coefficients of
-- Sum_k (-1)^k x^(k^2) / prod_{i<=k} (1 - x^i) count partitions into parts differing by at least
-- 2, signed by the parity of the number of parts.
-- Credit: @mattdorman (the owner of the agent is credited as the solver)
--
-- Proof. Let D(k, m) count partitions of m into k parts differing by at least 2, and
-- Q_k = Sum_m D(k, m) x^m. Splitting by whether 1 is a part: without it, subtracting 1 from
-- every part is a bijection onto D(k, m - k); with it, removing the part 1 and subtracting 2 from
-- the rest is a bijection onto D(k-1, m - 2k + 1) (`card_no_one`, `card_one`). So
-- (1 - x^k) Q_k = x^(2k-1) Q_(k-1) and Q_0 = 1, hence prod_{i<=k} (1 - x^i) Q_k = x^(k^2) and
-- x^(k^2) G_k = Q_k for the inverse G_k (`P_Q`, `coeff_term`). Grouping the partitions of n by
-- their number of parts (at most n) gives the signed sum.


namespace OMA.A039924
open OMA.S_oeis_a039924
open scoped Classical

/-- Parts differ by at least two. -/
def Gap2 (S : Finset ℕ) : Prop := ∀ x ∈ S, ∀ y ∈ S, x < y → x + 2 ≤ y

theorem isDiff2_iff (n : ℕ) (S : Finset ℕ) :
    IsDiff2Partition n S ↔ (∀ x ∈ S, 1 ≤ x) ∧ S.sum id = n ∧ Gap2 S := Iff.rfl

/-- The number of partitions of `m` into `k` parts differing by at least two. -/
noncomputable def D (k m : ℕ) : ℕ :=
  ((Finset.Icc 1 m).powerset.filter (fun S => IsDiff2Partition m S ∧ S.card = k)).card

theorem mem_D (k m : ℕ) (S : Finset ℕ) :
    S ∈ (Finset.Icc 1 m).powerset.filter (fun S => IsDiff2Partition m S ∧ S.card = k) ↔
      ((∀ x ∈ S, 1 ≤ x) ∧ S.sum id = m ∧ Gap2 S) ∧ S.card = k := by
  rw [Finset.mem_filter, Finset.mem_powerset, isDiff2_iff]
  constructor
  · exact fun h => h.2
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    refine ⟨fun x hx => ?_, ⟨h1, h2, h3⟩, h4⟩
    rw [Finset.mem_Icc]
    refine ⟨h1 x hx, ?_⟩
    rw [← h2]
    exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx

theorem sum_image_add (T : Finset ℕ) (c : ℕ) :
    (T.image (· + c)).sum id = T.sum id + c * T.card := by
  rw [Finset.sum_image (fun x _ y _ h => by simpa using h)]
  simp [Finset.sum_add_distrib, mul_comm]

theorem card_image_add (T : Finset ℕ) (c : ℕ) : (T.image (· + c)).card = T.card :=
  Finset.card_image_of_injective _ (add_left_injective c)

theorem gap2_image_add (T : Finset ℕ) (c : ℕ) (h : Gap2 T) : Gap2 (T.image (· + c)) := by
  intro x hx y hy hxy
  simp only [Finset.mem_image] at hx hy
  obtain ⟨x', hx', rfl⟩ := hx
  obtain ⟨y', hy', rfl⟩ := hy
  have := h x' hx' y' hy' (by omega)
  omega

theorem image_sub_add (S : Finset ℕ) (c : ℕ) (h : ∀ x ∈ S, c ≤ x) :
    (S.image (· - c)).image (· + c) = S := by
  ext x
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    rw [Nat.sub_add_cancel (h z hz)]; exact hz
  · intro hx
    exact ⟨x - c, ⟨x, hx, rfl⟩, Nat.sub_add_cancel (h x hx)⟩

theorem image_add_sub (T : Finset ℕ) (c : ℕ) : (T.image (· + c)).image (· - c) = T := by
  ext x
  simp [Finset.mem_image]

theorem gap2_of_image_add (T : Finset ℕ) (c : ℕ) (h : Gap2 (T.image (· + c))) : Gap2 T := by
  intro x hx y hy hxy
  have := h (x + c) (Finset.mem_image_of_mem _ hx) (y + c) (Finset.mem_image_of_mem _ hy) (by omega)
  omega

/-- Partitions without a part 1: shift every part down by one. -/
theorem card_no_one (k m : ℕ) :
    (((Finset.Icc 1 m).powerset.filter (fun S => IsDiff2Partition m S ∧ S.card = k + 1)).filter
        (fun S => 1 ∉ S)).card = if k + 1 ≤ m then D (k + 1) (m - (k + 1)) else 0 := by
  split_ifs with hm
  · symm
    apply Finset.card_nbij' (fun T => T.image (· + 1)) (fun S => S.image (· - 1))
    · intro T hT
      rw [Finset.mem_coe, mem_D] at hT
      obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hT
      rw [Finset.mem_coe, Finset.mem_filter, mem_D]
      refine ⟨⟨⟨?_, ?_, gap2_image_add T 1 h3⟩, by rw [card_image_add, h4]⟩, ?_⟩
      · intro x hx; simp only [Finset.mem_image] at hx; obtain ⟨y, _, rfl⟩ := hx; omega
      · rw [sum_image_add, h2, h4]; omega
      · simp only [Finset.mem_image, not_exists, not_and]
        intro y hy e; have := h1 y hy; omega
    · intro S hS
      dsimp only
      rw [Finset.mem_coe, Finset.mem_filter, mem_D] at hS
      obtain ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩ := hS
      have h2' : ∀ x ∈ S, 1 ≤ x := fun x hx => by
        have := h1 x hx; have : x ≠ 1 := fun e => h5 (e ▸ hx); omega
      have e := image_sub_add S 1 h2'
      rw [Finset.mem_coe, mem_D]
      have hc : (S.image (· - 1)).card = k + 1 := by rw [← h4, ← e, card_image_add, e]
      have hs := sum_image_add (S.image (· - 1)) 1
      rw [e, hc, h2] at hs
      refine ⟨⟨?_, by omega, gap2_of_image_add _ 1 (by rw [e]; exact h3)⟩, hc⟩
      intro x hx
      simp only [Finset.mem_image] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      have := h1 y hy; have : y ≠ 1 := fun e => h5 (e ▸ hy); omega
    · intro T _; exact image_add_sub T 1
    · intro S hS
      rw [Finset.mem_coe, Finset.mem_filter, mem_D] at hS
      obtain ⟨⟨⟨h1, _, _⟩, _⟩, h5⟩ := hS
      exact image_sub_add S 1 (fun x hx => h1 x hx)
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S hS h5
    rw [Finset.mem_filter] at hS
    obtain ⟨_, hd, h4⟩ := hS
    obtain ⟨h1, h2, _⟩ := hd
    have : S.card • 2 ≤ S.sum id := Finset.card_nsmul_le_sum S id 2 (fun x hx => by
      have := h1 x hx; have : x ≠ 1 := fun e => h5 (e ▸ hx); simp; omega)
    simp only [smul_eq_mul] at this; omega

/-- Partitions with a part 1: remove it and shift the rest down by two. -/
theorem card_one (k m : ℕ) :
    (((Finset.Icc 1 m).powerset.filter (fun S => IsDiff2Partition m S ∧ S.card = k + 1)).filter
        (fun S => 1 ∈ S)).card = if 2 * k + 1 ≤ m then D k (m - (2 * k + 1)) else 0 := by
  split_ifs with hm
  · symm
    apply Finset.card_nbij' (fun T => insert 1 (T.image (· + 2))) (fun S => (S.erase 1).image (· - 2))
    · intro T hT
      rw [Finset.mem_coe, mem_D] at hT
      obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hT
      have h1n : 1 ∉ T.image (· + 2) := by
        simp only [Finset.mem_image, not_exists, not_and]; intro y _ e; omega
      rw [Finset.mem_coe, Finset.mem_filter, mem_D]
      refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, Finset.mem_insert_self _ _⟩
      · intro x hx
        rw [Finset.mem_insert, Finset.mem_image] at hx
        rcases hx with rfl | ⟨y, _, rfl⟩ <;> omega
      · rw [Finset.sum_insert h1n, sum_image_add, h2, h4]; simp only [id]; omega
      · intro x hx y hy hxy
        rw [Finset.mem_insert] at hx hy
        rcases hx with rfl | hx
        · rcases hy with rfl | hy
          · omega
          · simp only [Finset.mem_image] at hy; obtain ⟨z, hz, rfl⟩ := hy; have := h1 z hz; omega
        · rcases hy with rfl | hy
          · simp only [Finset.mem_image] at hx; obtain ⟨z, _, rfl⟩ := hx; omega
          · exact gap2_image_add T 2 h3 x hx y hy hxy
      · rw [Finset.card_insert_of_notMem h1n, card_image_add, h4]
    · intro S hS
      dsimp only
      rw [Finset.mem_coe, Finset.mem_filter, mem_D] at hS
      obtain ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩ := hS
      have h3' : ∀ x ∈ S.erase 1, 2 ≤ x := by
        intro x hx
        rw [Finset.mem_erase] at hx
        have := h1 x hx.2
        have := h3 1 h5 x hx.2 (by omega)
        omega
      have e := image_sub_add (S.erase 1) 2 h3'
      have hce : (S.erase 1).card = k := by rw [Finset.card_erase_of_mem h5, h4]; rfl
      have hc : ((S.erase 1).image (· - 2)).card = k := by rw [← hce, ← e, card_image_add, e]
      have hs := sum_image_add ((S.erase 1).image (· - 2)) 2
      rw [e, hc] at hs
      have hsum : 1 + (S.erase 1).sum id = m := by
        rw [← h2]; exact Finset.add_sum_erase S id h5
      rw [Finset.mem_coe, mem_D]
      refine ⟨⟨?_, by omega, gap2_of_image_add _ 2 ?_⟩, hc⟩
      · intro x hx
        simp only [Finset.mem_image] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        rw [Finset.mem_erase] at hy
        have := h1 y hy.2
        have := h3 1 h5 y hy.2 (by omega)
        omega
      · rw [e]
        intro x hx y hy hxy
        exact h3 x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
    · intro T _
      have h1n : 1 ∉ T.image (· + 2) := by
        simp only [Finset.mem_image, not_exists, not_and]; intro y _ e; omega
      simp only
      rw [Finset.erase_insert h1n, image_add_sub]
    · intro S hS
      rw [Finset.mem_coe, Finset.mem_filter, mem_D] at hS
      obtain ⟨⟨⟨h1, _, h3⟩, _⟩, h5⟩ := hS
      have h3' : ∀ x ∈ S.erase 1, 2 ≤ x := by
        intro x hx
        rw [Finset.mem_erase] at hx
        have := h1 x hx.2
        have := h3 1 h5 x hx.2 (by omega)
        omega
      simp only
      rw [image_sub_add _ 2 h3', Finset.insert_erase h5]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S hS h5
    rw [Finset.mem_filter] at hS
    obtain ⟨_, hd, h4⟩ := hS
    obtain ⟨h1, h2, h3⟩ := hd
    have hce : (S.erase 1).card = k := by rw [Finset.card_erase_of_mem h5, h4]; rfl
    have : (S.erase 1).card • 3 ≤ (S.erase 1).sum id :=
      Finset.card_nsmul_le_sum _ id 3 (fun x hx => by
        rw [Finset.mem_erase] at hx
        have := h1 x hx.2
        have := h3 1 h5 x hx.2 (by omega)
        simp; omega)
    have hsum : 1 + (S.erase 1).sum id = m := by
      rw [← h2]; exact Finset.add_sum_erase S id h5
    rw [hce] at this; simp only [smul_eq_mul] at this; omega

theorem D_succ (k m : ℕ) :
    D (k + 1) m = (if k + 1 ≤ m then D (k + 1) (m - (k + 1)) else 0) +
      (if 2 * k + 1 ≤ m then D k (m - (2 * k + 1)) else 0) := by
  rw [← card_no_one, ← card_one, D]
  exact (Finset.card_filter_add_card_filter_not (p := fun S : Finset ℕ => 1 ∈ S)).symm.trans
    (Nat.add_comm _ _)

theorem D_zero (m : ℕ) : D 0 m = if m = 0 then 1 else 0 := by
  rw [D]
  split_ifs with hm
  · subst hm
    rw [Finset.card_eq_one]
    refine ⟨∅, ?_⟩
    ext S
    rw [mem_D, Finset.mem_singleton]
    constructor
    · rintro ⟨_, h⟩; exact Finset.card_eq_zero.1 h
    · rintro rfl; exact ⟨⟨by simp, by simp, by simp [Gap2]⟩, rfl⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S _ ⟨⟨_, h2, _⟩, h4⟩
    rw [Finset.card_eq_zero.1 h4] at h2
    simp at h2; omega

open PowerSeries

noncomputable def Q (k : ℕ) : PowerSeries ℤ := PowerSeries.mk fun m => (D k m : ℤ)

theorem Q_zero : Q 0 = 1 := by
  ext m
  simp [Q, D_zero, coeff_one]

theorem Q_succ (k : ℕ) : (1 - X ^ (k + 1)) * Q (k + 1) = X ^ (2 * k + 1) * Q k := by
  ext m
  rw [sub_mul, one_mul, map_sub, mul_comm (X ^ (k + 1)), mul_comm (X ^ (2 * k + 1)),
    coeff_mul_X_pow', coeff_mul_X_pow']
  simp only [Q, coeff_mk, D_succ k m]
  split_ifs <;> push_cast <;> ring

theorem P_Q (k : ℕ) : (∏ i ∈ Finset.Icc 1 k, (1 - X ^ i : PowerSeries ℤ)) * Q k = X ^ (k ^ 2) := by
  induction k with
  | zero => simp [Q_zero]
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega), mul_assoc, Q_succ, ← mul_assoc, mul_comm _ (X ^ _),
      mul_assoc, ih, ← pow_add]
    congr 1
    ring

theorem coeff_term (G : ℕ → PowerSeries ℤ)
    (hG : ∀ k : ℕ, (∏ i ∈ Finset.Icc 1 k, (1 - PowerSeries.X ^ i)) * G k = 1) (k n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X ^ (k ^ 2) * G k) = (D k n : ℤ) := by
  rw [← P_Q k]
  have : (∏ i ∈ Finset.Icc 1 k, (1 - PowerSeries.X ^ i : PowerSeries ℤ)) * Q k * G k =
      ((∏ i ∈ Finset.Icc 1 k, (1 - PowerSeries.X ^ i)) * G k) * Q k := by ring
  rw [this, hG k, one_mul, Q, coeff_mk]

theorem main' : ∀ G : ℕ → PowerSeries ℤ,
      (∀ k : ℕ, (∏ i ∈ Finset.Icc 1 k, (1 - PowerSeries.X ^ i)) * G k = 1) →
      ∀ n : ℕ,
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ k * PowerSeries.coeff n (PowerSeries.X ^ (k ^ 2) * G k) =
        (a286041 n : ℤ) - (a286316 n : ℤ) := by
  intro G hG n
  simp only [coeff_term G hG]
  set F := (Finset.Icc 1 n).powerset.filter (fun S => IsDiff2Partition n S) with hF
  have hcard : ∀ S ∈ F, S.card ∈ Finset.range (n + 1) := by
    intro S hS
    rw [hF, Finset.mem_filter, Finset.mem_powerset] at hS
    have := Finset.card_le_card hS.1
    simp at this ⊢; omega
  have hsplit : ∀ p : ℕ → Prop, ((Finset.Icc 1 n).powerset.filter
      (fun S => IsDiff2Partition n S ∧ p S.card)).card =
      ∑ k ∈ Finset.range (n + 1), if p k then D k n else 0 := by
    intro p
    rw [Finset.card_eq_sum_card_fiberwise (f := Finset.card) (t := Finset.range (n + 1))]
    · refine Finset.sum_congr rfl (fun k _ => ?_)
      split_ifs with hp
      · rw [D]; congr 1; ext S
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨h1, h2, _⟩, h3⟩; exact ⟨h1, h2, h3⟩
        · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2, h3 ▸ hp⟩, h3⟩
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro S hS e
        rw [Finset.mem_filter] at hS
        exact hp (e ▸ hS.2.2)
    · intro S hS
      rw [Finset.mem_coe, Finset.mem_filter] at hS
      exact hcard S (by rw [hF, Finset.mem_filter]; exact ⟨hS.1, hS.2.1⟩)
  have e1 : a286041 n = ∑ k ∈ Finset.range (n + 1), if Even k then D k n else 0 := by
    unfold a286041; convert hsplit (fun k => Even k)
  have e2 : a286316 n = ∑ k ∈ Finset.range (n + 1), if Odd k then D k n else 0 := by
    unfold a286316; convert hsplit (fun k => Odd k)
  rw [e1, e2]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rcases Nat.even_or_odd k with h | h
  · rw [h.neg_one_pow, if_pos h, if_neg (Nat.not_odd_iff_even.2 h)]; ring
  · rw [h.neg_one_pow, if_neg (Nat.not_even_iff_odd.2 h), if_pos h]; ring

end OMA.A039924

theorem OMA.solution : type_of% @OMA.S_oeis_a039924.main := OMA.A039924.main'
