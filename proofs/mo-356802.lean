import OMAStatements.S_mo_356802
import Mathlib

open OMA.S_mo_356802

/-- Lattice point number `t` of the `k × k` grid with spacing `s`. -/
noncomputable def OMA.pt356802 (s : ℝ) (k t : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[s * ((t / k : ℕ) : ℝ), s * ((t % k : ℕ) : ℝ)]

theorem OMA.nsq356802 (w : EuclideanSpace ℝ (Fin 2)) : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

theorem OMA.pta356802 (s : ℝ) (k t : ℕ) :
    (OMA.pt356802 s k t) 0 = s * ((t / k : ℕ) : ℝ) := by
  simp [OMA.pt356802]

theorem OMA.ptb356802 (s : ℝ) (k t : ℕ) :
    (OMA.pt356802 s k t) 1 = s * ((t % k : ℕ) : ℝ) := by
  simp [OMA.pt356802]

theorem OMA.dsq356802 (s : ℝ) (k t t' : ℕ) :
    ‖OMA.pt356802 s k t - OMA.pt356802 s k t'‖ ^ 2
      = s ^ 2 * ((((t / k : ℕ) : ℝ) - ((t' / k : ℕ) : ℝ)) ^ 2
        + (((t % k : ℕ) : ℝ) - ((t' % k : ℕ) : ℝ)) ^ 2) := by
  rw [OMA.nsq356802, PiLp.sub_apply, PiLp.sub_apply, OMA.pta356802, OMA.ptb356802,
    OMA.pta356802, OMA.ptb356802]
  ring

theorem OMA.natsq356802 (m n R : ℕ) (h : m + R ≤ n ∨ n + R ≤ m) :
    (R : ℝ) ^ 2 ≤ ((m : ℝ) - (n : ℝ)) ^ 2 := by
  have hR : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
  rcases h with h | h
  · have h' : (m : ℝ) + (R : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
    nlinarith
  · have h' : (n : ℝ) + (R : ℝ) ≤ (m : ℝ) := by exact_mod_cast h
    nlinarith

theorem OMA.sep356802 (k t t' : ℕ) (h : t ≠ t') :
    (1 : ℝ) ≤ (((t / k : ℕ) : ℝ) - ((t' / k : ℕ) : ℝ)) ^ 2
      + (((t % k : ℕ) : ℝ) - ((t' % k : ℕ) : ℝ)) ^ 2 := by
  have hne : t / k ≠ t' / k ∨ t % k ≠ t' % k := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    apply h
    rw [← Nat.div_add_mod t k, ← Nat.div_add_mod t' k, hcon.1, hcon.2]
  rcases hne with h1 | h1
  · have h2 := OMA.natsq356802 (t / k) (t' / k) 1 (by omega)
    have h3 := sq_nonneg ((((t % k : ℕ) : ℝ)) - ((t' % k : ℕ) : ℝ))
    rw [Nat.cast_one, one_pow] at h2
    linarith
  · have h2 := OMA.natsq356802 (t % k) (t' % k) 1 (by omega)
    have h3 := sq_nonneg ((((t / k : ℕ) : ℝ)) - ((t' / k : ℕ) : ℝ))
    rw [Nat.cast_one, one_pow] at h2
    linarith

theorem OMA.count356802 (k R i : ℕ) :
    ((Finset.univ : Finset (Fin (k * k))).filter (fun j =>
      (j.val / k < i / k + R ∧ i / k < j.val / k + R)
        ∧ (j.val % k < i % k + R ∧ i % k < j.val % k + R))).card ≤ (2 * R) * (2 * R) := by
  calc ((Finset.univ : Finset (Fin (k * k))).filter (fun j =>
      (j.val / k < i / k + R ∧ i / k < j.val / k + R)
        ∧ (j.val % k < i % k + R ∧ i % k < j.val % k + R))).card
      ≤ (Finset.range (2 * R) ×ˢ Finset.range (2 * R)).card := by
        apply Finset.card_le_card_of_injOn
          (fun j : Fin (k * k) => (j.val / k + R - i / k, j.val % k + R - i % k))
        · intro j hj
          have hj' := (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).2
          rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range]
          constructor
          · show j.val / k + R - i / k < 2 * R
            omega
          · show j.val % k + R - i % k < 2 * R
            omega
        · intro j hj j' hj' heq
          have hj1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).2
          have hj2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hj')).2
          have e1 : j.val / k + R - i / k = j'.val / k + R - i / k := congrArg Prod.fst heq
          have e2 : j.val % k + R - i % k = j'.val % k + R - i % k := congrArg Prod.snd heq
          have e3 : j.val / k = j'.val / k := by omega
          have e4 : j.val % k = j'.val % k := by omega
          apply Fin.ext
          rw [← Nat.div_add_mod j.val k, ← Nat.div_add_mod j'.val k, e3, e4]
    _ = (2 * R) * (2 * R) := by rw [Finset.card_product, Finset.card_range]

theorem OMA.inner356802 (s : ℝ) (hs : 0 < s) (k R : ℕ) (hR : 0 < R) (i : Fin (k * k)) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (k * k) => j ≠ i),
        (‖OMA.pt356802 s k i.val - OMA.pt356802 s k j.val‖ ^ 2)⁻¹
      ≤ (((2 * R) * (2 * R) : ℕ) : ℝ) * (s ^ 2)⁻¹
        + ((k * k : ℕ) : ℝ) * (s ^ 2 * (R : ℝ) ^ 2)⁻¹ := by
  have hs2 : 0 < s ^ 2 := by positivity
  have hRr : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  rw [← Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun j : Fin (k * k) => j ≠ i))
    (fun j => (j.val / k < i.val / k + R ∧ i.val / k < j.val / k + R)
        ∧ (j.val % k < i.val % k + R ∧ i.val % k < j.val % k + R))]
  apply add_le_add
  · refine (Finset.sum_le_card_nsmul _ _ ((s ^ 2)⁻¹) ?_).trans ?_
    · intro j hj
      have hji : j ≠ i := (Finset.mem_filter.1 (Finset.mem_filter.1 hj).1).2
      rw [OMA.dsq356802]
      have hsep := OMA.sep356802 k i.val j.val (fun h => hji (Fin.ext h.symm))
      apply inv_anti₀ hs2
      nlinarith
    · rw [nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (inv_nonneg.2 hs2.le)
      have hc := OMA.count356802 k R i.val
      have hsub := Finset.card_le_card (Finset.filter_subset_filter
        (fun j : Fin (k * k) => (j.val / k < i.val / k + R ∧ i.val / k < j.val / k + R)
          ∧ (j.val % k < i.val % k + R ∧ i.val % k < j.val % k + R))
        (Finset.filter_subset (fun j : Fin (k * k) => j ≠ i) Finset.univ))
      exact_mod_cast hsub.trans hc
  · refine (Finset.sum_le_card_nsmul _ _ ((s ^ 2 * (R : ℝ) ^ 2)⁻¹) ?_).trans ?_
    · intro j hj
      have hnp := (Finset.mem_filter.1 hj).2
      rw [OMA.dsq356802]
      apply inv_anti₀ (by positivity)
      apply mul_le_mul_of_nonneg_left _ hs2.le
      rcases not_and_or.1 hnp with h | h
      · have h2 := OMA.natsq356802 (i.val / k) (j.val / k) R (by omega)
        have h3 := sq_nonneg ((((i.val % k : ℕ) : ℝ)) - ((j.val % k : ℕ) : ℝ))
        linarith
      · have h2 := OMA.natsq356802 (i.val % k) (j.val % k) R (by omega)
        have h3 := sq_nonneg ((((i.val / k : ℕ) : ℝ)) - ((j.val / k : ℕ) : ℝ))
        linarith
    · rw [nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hcard : ((Finset.univ.filter (fun j : Fin (k * k) => j ≠ i)).filter
          (fun j => ¬ ((j.val / k < i.val / k + R ∧ i.val / k < j.val / k + R)
            ∧ (j.val % k < i.val % k + R ∧ i.val % k < j.val % k + R)))).card ≤ k * k := by
        refine (Finset.card_le_univ _).trans ?_
        rw [Fintype.card_fin]
      exact_mod_cast hcard

theorem OMA.F356802 (s : ℝ) (hs : 0 < s) (k R : ℕ) (hR : 0 < R) (hk : 0 < k)
    (h1 : 2 ≤ s ^ 2 * (R : ℝ) ^ 2) (h2 : 8 * (R : ℝ) ^ 2 ≤ s ^ 2 * ((k : ℝ) * k)) :
    F (fun t : Fin (k * k) => OMA.pt356802 s k t.val) ≤ 1 := by
  unfold F
  have hs2 : 0 < s ^ 2 := by positivity
  have hN : (0 : ℝ) < ((k * k : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hk hk
  have hsum : ∑ i : Fin (k * k), ∑ j ∈ Finset.univ.filter (fun j : Fin (k * k) => j ≠ i),
        (‖OMA.pt356802 s k i.val - OMA.pt356802 s k j.val‖ ^ 2)⁻¹
      ≤ ∑ _i : Fin (k * k), ((((2 * R) * (2 * R) : ℕ) : ℝ) * (s ^ 2)⁻¹
        + ((k * k : ℕ) : ℝ) * (s ^ 2 * (R : ℝ) ^ 2)⁻¹) :=
    Finset.sum_le_sum (fun i _ => OMA.inner356802 s hs k R hR i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hB1 : (((2 * R) * (2 * R) : ℕ) : ℝ) * (s ^ 2)⁻¹ ≤ ((k * k : ℕ) : ℝ) / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hs2]
    push_cast
    nlinarith
  have hB2 : ((k * k : ℕ) : ℝ) * (s ^ 2 * (R : ℝ) ^ 2)⁻¹ ≤ ((k * k : ℕ) : ℝ) / 2 := by
    have h3 : (s ^ 2 * (R : ℝ) ^ 2)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
    have h4 := mul_le_mul_of_nonneg_left h3 hN.le
    linarith
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  refine hsum.trans ?_
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add hB1 hB2) hN.le]

theorem OMA.inj356802 (s : ℝ) (hs : 0 < s) (k : ℕ) :
    Function.Injective (fun t : Fin (k * k) => OMA.pt356802 s k t.val) := by
  intro t t' h
  have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h
  have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h
  simp only [OMA.pta356802, OMA.ptb356802] at h0 h1
  have e0 : t.val / k = t'.val / k := by exact_mod_cast mul_left_cancel₀ hs.ne' h0
  have e1 : t.val % k = t'.val % k := by exact_mod_cast mul_left_cancel₀ hs.ne' h1
  apply Fin.ext
  rw [← Nat.div_add_mod t.val k, ← Nat.div_add_mod t'.val k, e0, e1]

theorem OMA.norm356802 (s : ℝ) (hs : 0 < s) (k : ℕ) (hk : 0 < k) :
    confNorm (fun t : Fin (k * k) => OMA.pt356802 s k t.val)
      < 2 * s * ((k * k : ℕ) : ℝ) := by
  unfold confNorm
  have hkr : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hN : (0 : ℝ) < ((k * k : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hk hk
  rw [Real.sqrt_lt' (by positivity)]
  have hb : ∀ t : Fin (k * k), ‖OMA.pt356802 s k t.val‖ ^ 2 ≤ 2 * s ^ 2 * (k : ℝ) ^ 2 := by
    intro t
    rw [OMA.nsq356802, OMA.pta356802, OMA.ptb356802]
    have h1 : t.val / k < k := Nat.div_lt_of_lt_mul t.isLt
    have h2 : t.val % k < k := Nat.mod_lt _ hk
    have h1' : ((t.val / k : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1.le
    have h2' : ((t.val % k : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast h2.le
    have h10 : (0 : ℝ) ≤ ((t.val / k : ℕ) : ℝ) := Nat.cast_nonneg _
    have h20 : (0 : ℝ) ≤ ((t.val % k : ℕ) : ℝ) := Nat.cast_nonneg _
    have h3 := mul_le_mul h1' h1' h10 hkr.le
    have h4 := mul_le_mul h2' h2' h20 hkr.le
    have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
    nlinarith [mul_le_mul_of_nonneg_left h3 hs2, mul_le_mul_of_nonneg_left h4 hs2]
  calc ∑ t : Fin (k * k), ‖OMA.pt356802 s k t.val‖ ^ 2
      ≤ ∑ _t : Fin (k * k), 2 * s ^ 2 * (k : ℝ) ^ 2 := Finset.sum_le_sum (fun t _ => hb t)
    _ = ((k * k : ℕ) : ℝ) * (2 * s ^ 2 * (k : ℝ) ^ 2) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ < (2 * s * ((k * k : ℕ) : ℝ)) ^ 2 := by
      push_cast
      have hpos : 0 < s ^ 2 * ((k : ℝ) ^ 2 * (k : ℝ) ^ 2) := by positivity
      nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_356802.main := by
  rintro ⟨c, hc, N₀, h⟩
  have hs : 0 < c / 2 := by positivity
  obtain ⟨R, hR⟩ := exists_nat_gt (2 / (c / 2))
  have hRr : (0 : ℝ) < (R : ℝ) := lt_trans (div_pos (by norm_num) hs) hR
  have hRpos : 0 < R := by exact_mod_cast hRr
  obtain ⟨k, hk⟩ := exists_nat_gt (max (N₀ : ℝ) (3 * (R : ℝ) / (c / 2)))
  have hkN : (N₀ : ℝ) < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk
  have hkR : 3 * (R : ℝ) / (c / 2) < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
  have hkr : (0 : ℝ) < (k : ℝ) := lt_trans (div_pos (mul_pos (by norm_num) hRr) hs) hkR
  have hkpos : 0 < k := by exact_mod_cast hkr
  have h1 : 2 ≤ (c / 2) ^ 2 * (R : ℝ) ^ 2 := by
    have h3 : 2 < (R : ℝ) * (c / 2) := by
      rw [div_lt_iff₀ hs] at hR
      exact hR
    nlinarith
  have h2 : 8 * (R : ℝ) ^ 2 ≤ (c / 2) ^ 2 * ((k : ℝ) * k) := by
    have h3 : 3 * (R : ℝ) < (k : ℝ) * (c / 2) := by
      rw [div_lt_iff₀ hs] at hkR
      exact hkR
    nlinarith
  have hN : N₀ ≤ k * k := by
    have h3 : N₀ < k := by exact_mod_cast hkN
    nlinarith
  have hcon := h (k * k) hN _ (OMA.inj356802 (c / 2) hs k)
    (OMA.F356802 (c / 2) hs k R hRpos hkpos h1 h2)
  have hn := OMA.norm356802 (c / 2) hs k hkpos
  have e : 2 * (c / 2) * ((k * k : ℕ) : ℝ) = c * ((k * k : ℕ) : ℝ) := by ring
  rw [e] at hn
  linarith
