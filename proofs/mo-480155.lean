import OMAStatements.S_mo_480155

open OMA.S_mo_480155 Filter Topology Finset

namespace WeylAux

noncomputable def Phi {d : ℕ} (θ : Fin d → ℝ) (n : Fin d → ℕ) : ℝ :=
  ∏ i, (1 - Real.cos (2 * Real.pi * θ i * (n i : ℝ)))

def IsDown {d : ℕ} (D : Finset (Fin d → ℕ)) : Prop :=
  ∀ n ∈ D, ∀ m : Fin d → ℕ, (∀ i, 1 ≤ m i) → (∀ i, m i ≤ n i) → m ∈ D

lemma Phi_abs_le {d : ℕ} (θ : Fin d → ℝ) (n : Fin d → ℕ) : |Phi θ n| ≤ 2 ^ d := by
  unfold Phi
  rw [Finset.abs_prod]
  calc ∏ i, |1 - Real.cos (2 * Real.pi * θ i * (n i : ℝ))| ≤ ∏ _i : Fin d, (2 : ℝ) :=
        Finset.prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => by
          rw [abs_le]
          constructor <;> nlinarith [Real.cos_le_one (2 * Real.pi * θ i * (n i : ℝ)),
            Real.neg_one_le_cos (2 * Real.pi * θ i * (n i : ℝ))])
    _ = 2 ^ d := by simp

lemma Phi_cons {d : ℕ} (θ : Fin (d + 1) → ℝ) (a : ℕ) (n' : Fin d → ℕ) :
    Phi θ (Fin.cons a n' : Fin (d + 1) → ℕ) =
      (1 - Real.cos (2 * Real.pi * θ 0 * (a : ℝ))) * Phi (Fin.tail θ) n' := by
  simp [Phi, Fin.prod_univ_succ, Fin.tail]

lemma sum_pi_succ {d : ℕ} (s : Finset ℕ) (h : (Fin (d + 1) → ℕ) → ℝ) :
    ∑ n ∈ Fintype.piFinset (fun _ : Fin (d + 1) => s), h n =
      ∑ a ∈ s, ∑ n' ∈ Fintype.piFinset (fun _ : Fin d => s), h (Fin.cons a n' : Fin (d + 1) → ℕ) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij' (fun n _ => (n 0, Fin.tail n)) (fun p _ => (Fin.cons p.1 p.2 : Fin (d + 1) → ℕ))
    ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Fintype.mem_piFinset] at hn
    simp only [Finset.mem_product, Fintype.mem_piFinset]
    exact ⟨hn 0, fun i => hn i.succ⟩
  · intro p hp
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hp
    simp only [Fintype.mem_piFinset]
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hp.1
    · simpa using hp.2 j
  · intro n _
    simp
  · intro p _
    simp
  · intro n _
    simp

lemma fiber {d : ℕ} (D : Finset (Fin (d + 1) → ℕ)) (hD : IsDown D) (B : ℕ) (n' : Fin d → ℕ)
    (hn' : ∀ i, 1 ≤ n' i) :
    ∃ m ≤ B, ∀ a, (a ∈ Icc 1 B ∧ (Fin.cons a n' : Fin (d + 1) → ℕ) ∈ D) ↔ a ∈ Icc 1 m := by
  by_cases hne : ∃ a, a ∈ Icc 1 B ∧ (Fin.cons a n' : Fin (d + 1) → ℕ) ∈ D
  · set S := (Icc 1 B).filter (fun a => (Fin.cons a n' : Fin (d + 1) → ℕ) ∈ D) with hS
    have hSne : S.Nonempty := by
      obtain ⟨a, ha⟩ := hne
      exact ⟨a, by simp [hS, ha.1, ha.2]⟩
    have hm : S.max' hSne ∈ S := Finset.max'_mem S hSne
    simp only [hS, Finset.mem_filter, Finset.mem_Icc] at hm
    refine ⟨S.max' hSne, hm.1.2, fun a => ?_⟩
    constructor
    · rintro ⟨ha, haD⟩
      have : a ∈ S := by simp [hS, ha, haD]
      have := Finset.le_max' S a this
      simp only [Finset.mem_Icc] at ha ⊢
      exact ⟨ha.1, this⟩
    · intro ha
      simp only [Finset.mem_Icc] at ha
      refine ⟨by simp only [Finset.mem_Icc]; exact ⟨ha.1, ha.2.trans hm.1.2⟩, ?_⟩
      refine hD _ hm.2 _ ?_ ?_
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using ha.1
        · simpa using hn' j
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using ha.2
        · simp
  · refine ⟨0, Nat.zero_le _, fun a => ?_⟩
    constructor
    · rintro ⟨ha, haD⟩
      exact absurd ⟨a, ha, haD⟩ hne
    · intro ha
      simp only [Finset.mem_Icc] at ha
      omega

noncomputable def KK (C : ℝ) : ℕ → ℝ
  | 0 => 0
  | d + 1 => KK C d + 2 ^ d * C

lemma KK_nonneg (C : ℝ) (hC : 0 ≤ C) (d : ℕ) : 0 ≤ KK C d := by
  induction d with
  | zero => simp [KK]
  | succ d ih => simp only [KK]; positivity

lemma claim (C : ℝ) : ∀ (d : ℕ) (θ : Fin d → ℝ),
    (∀ i (m : ℕ), |∑ a ∈ Icc 1 m, Real.cos (2 * Real.pi * θ i * (a : ℝ))| ≤ C) →
    ∀ (B : ℕ), 1 ≤ B → ∀ D : Finset (Fin d → ℕ),
      D ⊆ Fintype.piFinset (fun _ => Icc 1 B) → IsDown D →
      |∑ n ∈ D, Phi θ n - (D.card : ℝ)| ≤ KK C d * (B : ℝ) ^ d / B := by
  intro d
  induction d with
  | zero =>
    intro θ _ B _ D _ _
    simp [Phi, KK]
  | succ d ih =>
    intro θ hC B hB D hDsub hDown
    set PB : Finset (Fin d → ℕ) := Fintype.piFinset (fun _ => Icc 1 B) with hPB
    have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
    -- splitting a sum over D
    have split : ∀ f : (Fin (d + 1) → ℕ) → ℝ, ∑ n ∈ D, f n =
        ∑ a ∈ Icc 1 B, ∑ n' ∈ PB, (if (Fin.cons a n' : Fin (d + 1) → ℕ) ∈ D then
          f (Fin.cons a n' : Fin (d + 1) → ℕ) else 0) := by
      intro f
      have h1 : ∑ n ∈ D, f n = ∑ n ∈ Fintype.piFinset (fun _ : Fin (d + 1) => Icc 1 B),
          (if n ∈ D then f n else 0) := by
        rw [← Finset.sum_filter]
        congr 1
        ext n
        simp only [Finset.mem_filter]
        exact ⟨fun h => ⟨hDsub h, h⟩, fun h => h.2⟩
      rw [h1, sum_pi_succ]
    set θ' : Fin d → ℝ := Fin.tail θ with hθ'
    set Da : ℕ → Finset (Fin d → ℕ) :=
      fun a => PB.filter (fun n' => (Fin.cons a n' : Fin (d + 1) → ℕ) ∈ D) with hDa
    have hDa_sub : ∀ a, Da a ⊆ PB := fun a => Finset.filter_subset _ _
    have hPB_pos : ∀ n' ∈ PB, ∀ i, 1 ≤ n' i := by
      intro n' hn' i
      rw [hPB, Fintype.mem_piFinset] at hn'
      exact (Finset.mem_Icc.mp (hn' i)).1
    have hDa_down : ∀ a, IsDown (Da a) := by
      intro a n' hn' m hm1 hmn
      simp only [hDa, Finset.mem_filter] at hn' ⊢
      refine ⟨?_, ?_⟩
      · rw [hPB, Fintype.mem_piFinset] at hn' ⊢
        intro i
        have := Finset.mem_Icc.mp (hn'.1 i)
        exact Finset.mem_Icc.mpr ⟨hm1 i, (hmn i).trans this.2⟩
      · refine hDown _ hn'.2 _ ?_ ?_
        · intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · have hDsub' := hDsub hn'.2
            rw [Fintype.mem_piFinset] at hDsub'
            simpa using (Finset.mem_Icc.mp (hDsub' 0)).1
          · simpa using hm1 j
        · intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp
          · simpa using hmn j
    set T : (Fin d → ℕ) → ℝ := fun n' => ∑ a ∈ Icc 1 B,
      (if (Fin.cons a n' : Fin (d + 1) → ℕ) ∈ D then Real.cos (2 * Real.pi * θ 0 * (a : ℝ)) else 0) with hT
    have hTb : ∀ n' ∈ PB, |T n'| ≤ C := by
      intro n' hn'
      obtain ⟨m, hmB, hfib⟩ := fiber D hDown B n' (hPB_pos n' hn')
      have : T n' = ∑ a ∈ Icc 1 m, Real.cos (2 * Real.pi * θ 0 * (a : ℝ)) := by
        rw [hT]
        simp only
        rw [← Finset.sum_filter]
        congr 1
        ext a
        simp only [Finset.mem_filter]
        exact hfib a
      rw [this]
      exact hC 0 m
    have hS : ∑ n ∈ D, Phi θ n =
        ∑ a ∈ Icc 1 B, ∑ n' ∈ Da a, Phi θ' n' - ∑ n' ∈ PB, Phi θ' n' * T n' := by
      rw [split]
      have e1 : ∀ a ∈ Icc 1 B, ∑ n' ∈ PB, (if (Fin.cons a n' : Fin (d + 1) → ℕ) ∈ D then
          Phi θ (Fin.cons a n' : Fin (d + 1) → ℕ) else 0) =
          ∑ n' ∈ Da a, Phi θ' n' - ∑ n' ∈ PB, Phi θ' n' *
            (if (Fin.cons a n' : Fin (d + 1) → ℕ) ∈ D then Real.cos (2 * Real.pi * θ 0 * (a : ℝ)) else 0) := by
        intro a _
        rw [hDa, Finset.sum_filter, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n' _ => ?_
        by_cases hp : (Fin.cons a n' : Fin (d + 1) → ℕ) ∈ D
        · simp only [hp, if_true, Phi_cons]
          ring
        · simp [hp]
      rw [Finset.sum_congr rfl e1, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n' _ => ?_
      rw [hT, Finset.mul_sum]
    have hC' : (D.card : ℝ) = ∑ a ∈ Icc 1 B, ((Da a).card : ℝ) := by
      have h1 := split (fun _ => (1 : ℝ))
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hDa, Finset.card_filter]
      push_cast
      rfl
    have herr : ∑ n ∈ D, Phi θ n - (D.card : ℝ) =
        ∑ a ∈ Icc 1 B, (∑ n' ∈ Da a, Phi θ' n' - ((Da a).card : ℝ)) - ∑ n' ∈ PB, Phi θ' n' * T n' := by
      rw [hS, hC', Finset.sum_sub_distrib]
      ring
    have hθC : ∀ i (m : ℕ), |∑ a ∈ Icc 1 m, Real.cos (2 * Real.pi * θ' i * (a : ℝ))| ≤ C :=
      fun i m => hC i.succ m
    have hA : |∑ a ∈ Icc 1 B, (∑ n' ∈ Da a, Phi θ' n' - ((Da a).card : ℝ))| ≤ KK C d * (B : ℝ) ^ d := by
      calc |∑ a ∈ Icc 1 B, (∑ n' ∈ Da a, Phi θ' n' - ((Da a).card : ℝ))|
          ≤ ∑ a ∈ Icc 1 B, |∑ n' ∈ Da a, Phi θ' n' - ((Da a).card : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a ∈ Icc 1 B, KK C d * (B : ℝ) ^ d / B := by
            refine Finset.sum_le_sum fun a _ => ?_
            exact ih θ' hθC B hB (Da a) (hDa_sub a) (hDa_down a)
        _ = KK C d * (B : ℝ) ^ d := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            simp only [Nat.add_sub_cancel]
            field_simp
    have hB' : |∑ n' ∈ PB, Phi θ' n' * T n'| ≤ 2 ^ d * C * (B : ℝ) ^ d := by
      calc |∑ n' ∈ PB, Phi θ' n' * T n'| ≤ ∑ n' ∈ PB, |Phi θ' n' * T n'| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n' ∈ PB, 2 ^ d * C := by
            refine Finset.sum_le_sum fun n' hn' => ?_
            rw [abs_mul]
            exact mul_le_mul (Phi_abs_le θ' n') (hTb n' hn') (abs_nonneg _) (by positivity)
        _ = 2 ^ d * C * (B : ℝ) ^ d := by
            rw [Finset.sum_const, nsmul_eq_mul, hPB, Fintype.card_piFinset]
            simp
            ring
    rw [herr]
    calc |∑ a ∈ Icc 1 B, (∑ n' ∈ Da a, Phi θ' n' - ((Da a).card : ℝ)) - ∑ n' ∈ PB, Phi θ' n' * T n'|
        ≤ |∑ a ∈ Icc 1 B, (∑ n' ∈ Da a, Phi θ' n' - ((Da a).card : ℝ))| + |∑ n' ∈ PB, Phi θ' n' * T n'| :=
          abs_sub _ _
      _ ≤ KK C d * (B : ℝ) ^ d + 2 ^ d * C * (B : ℝ) ^ d := add_le_add hA hB'
      _ = KK C (d + 1) * (B : ℝ) ^ (d + 1) / B := by
          simp only [KK]
          field_simp
          ring

lemma cos_sum_bound (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 1) (m : ℕ) :
    |∑ a ∈ Icc 1 m, Real.cos (2 * Real.pi * θ * (a : ℝ))| ≤ 1 / Real.sin (Real.pi * θ) := by
  have hs : 0 < Real.sin (Real.pi * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have key : ∀ m : ℕ, 2 * Real.sin (Real.pi * θ) * ∑ a ∈ Icc 1 m, Real.cos (2 * Real.pi * θ * (a : ℝ)) =
      Real.sin (Real.pi * θ * (2 * m + 1)) - Real.sin (Real.pi * θ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
      have := Real.sin_sub_sin (Real.pi * θ * (2 * ((m + 1 : ℕ) : ℝ) + 1)) (Real.pi * θ * (2 * (m : ℝ) + 1))
      have e1 : (Real.pi * θ * (2 * ((m + 1 : ℕ) : ℝ) + 1) - Real.pi * θ * (2 * (m : ℝ) + 1)) / 2 =
          Real.pi * θ := by push_cast; ring
      have e2 : (Real.pi * θ * (2 * ((m + 1 : ℕ) : ℝ) + 1) + Real.pi * θ * (2 * (m : ℝ) + 1)) / 2 =
          2 * Real.pi * θ * ((m + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [e1, e2] at this
      linarith
  have hk := key m
  rw [abs_le]
  have hb1 := Real.sin_le_one (Real.pi * θ * (2 * m + 1))
  have hb2 := Real.neg_one_le_sin (Real.pi * θ * (2 * m + 1))
  have hb3 := Real.sin_le_one (Real.pi * θ)
  have hb4 := Real.neg_one_le_sin (Real.pi * θ)
  rw [div_eq_mul_inv]
  have hsi : Real.sin (Real.pi * θ) * (Real.sin (Real.pi * θ))⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
  constructor
  · nlinarith
  · nlinarith

lemma kernel_eq (d : ℕ) (L : ℝ) (hL : 0 < L) (x : Fin d → ℝ) (n : Fin d → ℕ) :
    eigfun d L n x * eigfun d L n x = (1 / L) ^ d * Phi (fun i => x i / L) n := by
  unfold eigfun Phi
  rw [← Finset.prod_mul_distrib, show (1 / L) ^ d = ∏ _i : Fin d, (1 / L) by simp, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h2 : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L := Real.mul_self_sqrt (by positivity)
  have hc : 2 * Real.pi * (x i / L) * (n i : ℝ) = 2 * (Real.pi * (n i : ℝ) * x i / L) := by ring
  rw [hc, Real.cos_two_mul]
  have := Real.sin_sq_add_cos_sq (Real.pi * (n i : ℝ) * x i / L)
  have e : Real.sqrt (2 / L) * Real.sin (Real.pi * (n i : ℝ) * x i / L) *
      (Real.sqrt (2 / L) * Real.sin (Real.pi * (n i : ℝ) * x i / L)) =
      (Real.sqrt (2 / L) * Real.sqrt (2 / L)) * Real.sin (Real.pi * (n i : ℝ) * x i / L) ^ 2 := by ring
  rw [e, h2]
  have : Real.sin (Real.pi * (n i : ℝ) * x i / L) ^ 2 = 1 - Real.cos (Real.pi * (n i : ℝ) * x i / L) ^ 2 := by
    linarith
  rw [this]
  field_simp
  ring

lemma modes_down (d : ℕ) (L E : ℝ) : IsDown (modes d L E) := by
  intro n hn m hm1 hmn
  simp only [modes, Finset.mem_filter, Fintype.mem_piFinset] at hn ⊢
  refine ⟨fun i => ?_, ?_⟩
  · have := Finset.mem_Icc.mp (hn.1 i)
    exact Finset.mem_Icc.mpr ⟨hm1 i, (hmn i).trans this.2⟩
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hn.2
    refine Finset.sum_le_sum fun i _ => ?_
    have : (m i : ℝ) ≤ n i := by exact_mod_cast hmn i
    have h0 : (0 : ℝ) ≤ m i := by positivity
    nlinarith

lemma modes_sub (d : ℕ) (L E : ℝ) :
    modes d L E ⊆ Fintype.piFinset (fun _ => Icc 1 ⌈L * Real.sqrt E⌉₊) := Finset.filter_subset _ _

lemma ratio_eq (d : ℕ) (L : ℝ) (hL : 0 < L) (x : Fin d → ℝ) (E : ℝ) :
    specKernel d L E x x / ids d L E =
      (∑ n ∈ modes d L E, Phi (fun i => x i / L) n) / ((modes d L E).card : ℝ) := by
  unfold specKernel ids
  simp_rw [kernel_eq d L hL x]
  rw [← Finset.mul_sum]
  by_cases hc : ((modes d L E).card : ℝ) = 0
  · simp [hc]
  · have hLd : L ^ d ≠ 0 := by positivity
    have h1 : (1 / L) ^ d * L ^ d = 1 := by rw [← mul_pow]; simp [hL.ne']
    field_simp
    rw [mul_right_comm, h1, one_mul]

lemma limit_aux (K L a : ℝ) (e : ℕ) (ha : 0 < a) :
    Tendsto (fun E : ℝ => K * (L * Real.sqrt E + 1) ^ e / (a * Real.sqrt E - 1) ^ (e + 1)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hF : Tendsto (fun t : ℝ => K * t⁻¹ * (L + t⁻¹) ^ e / (a - t⁻¹) ^ (e + 1)) atTop (𝓝 0) := by
    have h1 := ((tendsto_const_nhds (x := K)).mul hinv).mul ((tendsto_const_nhds (x := L)).add hinv |>.pow e)
    have h2 := ((tendsto_const_nhds (x := a)).sub hinv).pow (e + 1)
    have h3 := h1.div h2 (by simp; exact ha.ne')
    have h4 : Tendsto ((fun x : ℝ => K * x⁻¹ * (L + x⁻¹) ^ e) / fun x : ℝ => (a - x⁻¹) ^ (e + 1)) atTop (𝓝 0) := by
      simpa using h3
    exact h4
  have hG : Tendsto (fun t : ℝ => K * (L * t + 1) ^ e / (a * t - 1) ^ (e + 1)) atTop (𝓝 0) := by
    refine hF.congr' ?_
    filter_upwards [eventually_gt_atTop (2 / a)] with t ht
    have ht0 : 0 < t := lt_trans (by positivity) ht
    have h2 : 2 < a * t := by
      have := (div_lt_iff₀ ha).mp ht
      linarith
    have e1 : L * t + 1 = t * (L + t⁻¹) := by field_simp
    have e2 : a * t - 1 = t * (a - t⁻¹) := by field_simp
    have hne : a - t⁻¹ ≠ 0 := by
      intro h
      have : a * t - 1 = 0 := by rw [e2, h, mul_zero]
      linarith
    rw [e1, e2, mul_pow, mul_pow]
    have htne : t ≠ 0 := ht0.ne'
    have hp : (a - t⁻¹) ^ (e + 1) ≠ 0 := pow_ne_zero _ hne
    field_simp
    ring
  exact hG.comp Real.tendsto_sqrt_atTop

end WeylAux

theorem WeylAux.final (d : ℕ) (hd : 0 < d) (L : ℝ) (hL : 0 < L) (x : Fin d → ℝ)
    (hx : ∀ i, 0 < x i ∧ x i < L) :
    Tendsto (fun E : ℝ => specKernel d L E x x / ids d L E) atTop (𝓝 1) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  set θ : Fin (e + 1) → ℝ := fun i => x i / L with hθ
  have hθ0 : ∀ i, 0 < θ i := fun i => div_pos (hx i).1 hL
  have hθ1 : ∀ i, θ i < 1 := fun i => (div_lt_one hL).mpr (hx i).2
  have hsin : ∀ i, 0 < Real.sin (Real.pi * θ i) := fun i =>
    Real.sin_pos_of_pos_of_lt_pi (by have := hθ0 i; positivity) (by nlinarith [Real.pi_pos, hθ1 i])
  set C : ℝ := ∑ i, 1 / Real.sin (Real.pi * θ i) with hCdef
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun i _ => by have := hsin i; positivity
  have hC : ∀ i (m : ℕ), |∑ a ∈ Icc 1 m, Real.cos (2 * Real.pi * θ i * (a : ℝ))| ≤ C := fun i m =>
    (cos_sum_bound (θ i) (hθ0 i) (hθ1 i) m).trans
      (Finset.single_le_sum (f := fun i => 1 / Real.sin (Real.pi * θ i))
        (fun j _ => by have := hsin j; positivity) (Finset.mem_univ i))
  set K := KK C (e + 1) with hKdef
  have hK : 0 ≤ K := KK_nonneg C hC0 _
  have hsd : 0 < Real.sqrt ((e + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  set a : ℝ := L / (Real.pi * Real.sqrt ((e + 1 : ℕ) : ℝ)) with hadef
  have ha : 0 < a := by positivity
  have hsq : Real.sqrt ((e + 1 : ℕ) : ℝ) ^ 2 = ((e + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
  have hae : a ^ 2 * ((e + 1 : ℕ) : ℝ) * (Real.pi / L) ^ 2 = 1 := by
    rw [hadef, div_pow, mul_pow, hsq]
    field_simp
  have haL : a ≤ L := by
    rw [hadef, div_le_iff₀ (by positivity)]
    have h1 : (1 : ℝ) ≤ Real.sqrt ((e + 1 : ℕ) : ℝ) := by
      rw [Real.one_le_sqrt]
      exact_mod_cast Nat.succ_pos e
    have h2 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    have h3 : 1 ≤ Real.pi * Real.sqrt ((e + 1 : ℕ) : ℝ) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h3 hL.le]
  have hbound : ∀ᶠ E : ℝ in atTop,
      |(∑ n ∈ modes (e + 1) L E, Phi θ n) / ((modes (e + 1) L E).card : ℝ) - 1| ≤
        K * (L * Real.sqrt E + 1) ^ e / (a * Real.sqrt E - 1) ^ (e + 1) := by
    filter_upwards [eventually_gt_atTop ((3 / a) ^ 2)] with E hE
    set t := Real.sqrt E with ht
    have h3a : 3 / a < t := by
      rw [ht]
      exact Real.lt_sqrt_of_sq_lt hE
    have ht0 : 0 < t := lt_trans (by positivity) h3a
    have hat : 3 < a * t := by
      have := (div_lt_iff₀ ha).mp h3a
      linarith
    have hE0 : 0 ≤ E := le_of_lt (lt_of_le_of_lt (by positivity) hE)
    have htsq : t ^ 2 = E := Real.sq_sqrt hE0
    set B : ℕ := ⌈L * t⌉₊ with hBdef
    set m : ℕ := ⌊a * t⌋₊ with hmdef
    have hLt : 0 < L * t := by positivity
    have hB1 : 1 ≤ B := Nat.ceil_pos.mpr hLt
    have hBle : (B : ℝ) < L * t + 1 := Nat.ceil_lt_add_one hLt.le
    have hmge : a * t - 1 < (m : ℝ) := by
      have := Nat.lt_floor_add_one (a * t)
      linarith
    have hmle : (m : ℝ) ≤ a * t := Nat.floor_le (by positivity)
    have hmB : m ≤ B := by
      have : (m : ℝ) ≤ B := by
        calc (m : ℝ) ≤ a * t := hmle
          _ ≤ L * t := by nlinarith
          _ ≤ B := Nat.le_ceil _
      exact_mod_cast this
    have hm_pos : 1 ≤ m := by
      have : (2 : ℝ) < m := by linarith
      have : 2 < m := by exact_mod_cast this
      omega
    -- the cube of side m is inside the set of modes
    have hcube : Fintype.piFinset (fun _ : Fin (e + 1) => Icc 1 m) ⊆ modes (e + 1) L E := by
      intro n hn
      rw [Fintype.mem_piFinset] at hn
      simp only [modes, Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun i => ?_, ?_⟩
      · have := Finset.mem_Icc.mp (hn i)
        exact Finset.mem_Icc.mpr ⟨this.1, this.2.trans hmB⟩
      · have hsum : ∑ i, ((n i : ℝ)) ^ 2 ≤ ((e + 1 : ℕ) : ℝ) * (m : ℝ) ^ 2 := by
          calc ∑ i, ((n i : ℝ)) ^ 2 ≤ ∑ _i : Fin (e + 1), (m : ℝ) ^ 2 := by
                refine Finset.sum_le_sum fun i _ => ?_
                have h1 : (n i : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp (hn i)).2
                have h2 : (0 : ℝ) ≤ n i := by positivity
                nlinarith
            _ = ((e + 1 : ℕ) : ℝ) * (m : ℝ) ^ 2 := by simp
        have hm2 : (m : ℝ) ^ 2 ≤ (a * t) ^ 2 := by
          have h0 : (0 : ℝ) ≤ m := by positivity
          nlinarith
        calc (Real.pi / L) ^ 2 * ∑ i, ((n i : ℝ)) ^ 2
            ≤ (Real.pi / L) ^ 2 * (((e + 1 : ℕ) : ℝ) * (a * t) ^ 2) := by
              refine mul_le_mul_of_nonneg_left (hsum.trans ?_) (by positivity)
              exact mul_le_mul_of_nonneg_left hm2 (by positivity)
          _ = (a ^ 2 * ((e + 1 : ℕ) : ℝ) * (Real.pi / L) ^ 2) * t ^ 2 := by ring
          _ = E := by rw [hae, one_mul, htsq]
    have hcard : (m : ℝ) ^ (e + 1) ≤ ((modes (e + 1) L E).card : ℝ) := by
      have := Finset.card_le_card hcube
      rw [Fintype.card_piFinset] at this
      simp only [Nat.card_Icc, Nat.add_sub_cancel, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    have hmpos : (0 : ℝ) < m := by linarith
    have hcpos : (0 : ℝ) < ((modes (e + 1) L E).card : ℝ) := lt_of_lt_of_le (by positivity) hcard
    have hcl := claim C (e + 1) θ hC B hB1 (modes (e + 1) L E) (modes_sub _ _ _) (modes_down _ _ _)
    have hBpos : (0 : ℝ) < B := by exact_mod_cast hB1
    have e1 : K * (B : ℝ) ^ (e + 1) / B = K * (B : ℝ) ^ e := by
      field_simp
      ring
    rw [e1] at hcl
    rw [div_sub_one hcpos.ne', abs_div, abs_of_pos hcpos]
    calc |(∑ n ∈ modes (e + 1) L E, Phi θ n) - ((modes (e + 1) L E).card : ℝ)| /
          ((modes (e + 1) L E).card : ℝ)
        ≤ K * (B : ℝ) ^ e / ((modes (e + 1) L E).card : ℝ) :=
          div_le_div_of_nonneg_right hcl hcpos.le
      _ ≤ K * (B : ℝ) ^ e / (m : ℝ) ^ (e + 1) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hcard
      _ ≤ K * (L * t + 1) ^ e / (a * t - 1) ^ (e + 1) := by
          refine div_le_div₀ (by positivity) ?_ (pow_pos (by linarith) _) ?_
          · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hBpos.le hBle.le e) hK
          · exact pow_le_pow_left₀ (by linarith) hmge.le _
  have hlim := limit_aux K L a e ha
  have h0 : Tendsto (fun E : ℝ => |(∑ n ∈ modes (e + 1) L E, Phi θ n) /
      ((modes (e + 1) L E).card : ℝ) - 1|) atTop (𝓝 0) :=
    squeeze_zero' (Filter.Eventually.of_forall fun E => abs_nonneg _) hbound hlim
  have h1 : Tendsto (fun E : ℝ => (∑ n ∈ modes (e + 1) L E, Phi θ n) /
      ((modes (e + 1) L E).card : ℝ)) atTop (𝓝 1) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simpa [Real.dist_eq] using h0
  refine h1.congr fun E => ?_
  exact (ratio_eq (e + 1) L hL x E).symm

theorem OMA.solution : type_of% @OMA.S_mo_480155.main := by
  intro d hd L hL x hx
  exact WeylAux.final d hd L hL x hx
