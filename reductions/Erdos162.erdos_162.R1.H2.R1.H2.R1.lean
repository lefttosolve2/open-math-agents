import OMAReductions.R_Erdos162_erdos_162_R1_H2_R1

/-
A finite product criterion for the positive-density limit in Erdos 162.
Only comparable exponents are used. The product colouring needs a density
certificate in one layer, with a square-root loss in the threshold.
Credit: @billylubanski
-/

open Erdos162 Filter Finset Real
open scoped Topology

namespace OMA.R_Erdos162_erdos_162_R1_H2_R1_H2_R1

-- Each non-loop edge survives deletion of every vertex except its endpoints.
def H1 : Prop :=
  ∀ {n : ℕ} (c : Sym2 (Fin n) → Bool) (H : Finset (Fin n)) (b : Bool),
    ∑ v ∈ H, colourEdgeCount c (H.erase v) b = (H.card - 2) * colourEdgeCount c H b

-- Finite gluing at comparable exponents. No condition on larger layers.
def H2 : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 / 2 → ∃ K : ℝ, 0 ≤ K ∧
    ∀ m n : ℕ, 0 < m → m ≤ n → n ≤ 2*m →
      ∃ (k : ℕ) (c : Sym2 (Fin (2^(m+n))) → Bool), 2 ≤ k ∧
        (k : ℝ) ≤ F (2^m) α + (F (2^n) α : ℝ) + K * √m ∧
        ∀ H : Finset (Fin (2^(m+n))), H.card = k → ∀ b : Bool,
          α * (H.card.choose 2 : ℝ) < colourEdgeCount c H b

lemma lift_layer (h : H1) {N k : ℕ} {α : ℝ} {c : Sym2 (Fin N) → Bool} (hk : 2 ≤ k)
    (hbase : ∀ H : Finset (Fin N), H.card = k → ∀ b : Bool,
          α * (H.card.choose 2 : ℝ) < colourEdgeCount c H b) :
    IsBalancedAbove N α c k := by
  intro H
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    intro hH b
    rcases hH.eq_or_lt with hEq | hlt
    · exact hbase H hEq.symm b
    have hsum : ∑ _v ∈ H, α * ((H.card-1).choose 2 : ℝ) <
        ∑ v ∈ H, (colourEdgeCount c (H.erase v) b : ℝ) := by
      apply sum_lt_sum_of_nonempty (card_pos.mp (by omega))
      intro v hv
      have hcard := card_erase_of_mem hv
      have hv' := ih (H.erase v) (erase_ssubset hv) (by omega) b
      rwa [hcard] at hv'
    rw [sum_const, nsmul_eq_mul, ← Nat.cast_sum, h c H b, Nat.cast_mul] at hsum
    have hfactor : (H.card : ℝ) * ((H.card-1).choose 2 : ℝ) =
        ((H.card-2 : ℕ) : ℝ) * (H.card.choose 2 : ℝ) := by
      rw [Nat.cast_choose_two, Nat.cast_choose_two, Nat.cast_sub (by omega),
        Nat.cast_sub (by omega)]
      push_cast
      ring
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (H.card-2))
    linarith [congrArg (fun y : ℝ => α*y) hfactor]

lemma mono_F (α : ℝ) : Monotone (fun n => F n α) := by
  intro m n hmn
  have hne : {j : ℕ | ∃ c, IsBalancedAbove n α c j}.Nonempty := by
    refine ⟨n+1, fun _ => true, ?_⟩
    intro H hH
    have hc : H.card ≤ n := by simpa using H.card_le_univ
    omega
  obtain ⟨c, hc⟩ := Nat.sInf_mem hne
  let e := Fin.castLEEmb hmn
  apply Nat.sInf_le
  refine ⟨fun z => c (Sym2.map e z), ?_⟩
  intro H hH b
  have h := hc (H.map e) (by rw [card_map]; exact hH) b
  rw [card_map] at h
  suffices he : colourEdgeCount c (H.map e) b =
      colourEdgeCount (fun z => c (Sym2.map e z)) H b by rwa [he] at h
  unfold colourEdgeCount
  rw [sym2_map, filter_map, card_map]
  congr 1
  ext z
  simp only [mem_filter, Function.comp_apply]
  change (_ ∧ ¬(Sym2.map e z).IsDiag ∧ _) ↔ _
  rw [Sym2.isDiag_map e.injective]
  rfl

lemma corrected {f : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ m n, 0 < m → m ≤ n → n ≤ 2*m → f (m+n) ≤ f m + f n + K * √m)
    (m n : ℕ) (hm : 0 < m) (hmn : m ≤ n) (hn : n ≤ 2*m) :
    f (m+n) + 2*K*√(↑(m+n) : ℝ) ≤ (f m + 2*K*√m) + (f n + 2*K*√n) := by
  have hroot : √((m : ℝ) + n) ≤ √n + √m / 2 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h' := Real.sqrt_le_sqrt (show (m : ℝ) ≤ n by exact_mod_cast hmn)
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg m : (0 : ℝ) ≤ m),
      Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n),
      mul_le_mul_of_nonneg_right h' (sqrt_nonneg (m : ℝ))]
  rw [Nat.cast_add]
  linarith [h m n hm hmn hn, mul_le_mul_of_nonneg_left hroot hK]

lemma multiples {u : ℕ → ℝ}
    (h : ∀ m n, 0 < m → m ≤ n → n ≤ 2*m → u (m+n) ≤ u m + u n)
    {k : ℕ} (hk : 0 < k) {q : ℕ} (hq : 0 < q) : u (q*k) ≤ q * u k := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases he : q = 1
    · simp [he]
    let a := q / 2
    let b := q - a
    have ha : 0 < a := by unfold a; omega
    have hb : 0 < b := by unfold b a; omega
    have hs : a + b = q := by unfold b a; omega
    have hab : a ≤ b := by unfold b a; omega
    have hba : b ≤ 2*a := by unfold b a; omega
    have hp := h (a*k) (b*k) (Nat.mul_pos ha hk) (Nat.mul_le_mul_right k hab)
      (by rw [← mul_assoc]; exact Nat.mul_le_mul_right k hba)
    rw [← add_mul, hs] at hp
    refine hp.trans ((add_le_add (ih a (by omega) ha) (ih b (by omega) hb)).trans ?_)
    rw [← add_mul, ← Nat.cast_add, hs]

-- The infimum formula needs subadditivity only on the comparable pairs used
-- to split q copies of a fixed block into floor(q/2) and ceil(q/2) copies.
lemma balanced_fekete {u : ℕ → ℝ} (hu : Monotone u) (hp : ∀ n, 0 ≤ u n)
    (h : ∀ m n, 0 < m → m ≤ n → n ≤ 2*m → u (m+n) ≤ u m + u n) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => u n / n) atTop (𝓝 L) := by
  let S := (fun n : ℕ => u n / n) '' Set.Ici 1
  have hne : S.Nonempty := ⟨_, 1, Set.mem_Ici.mpr le_rfl, rfl⟩
  have hb : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, _, rfl⟩
    exact div_nonneg (hp n) (Nat.cast_nonneg _)
  refine ⟨sInf S, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro a ha
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact ha.trans_le (csInf_le hb ⟨n, hn, rfl⟩)
  intro a ha
  obtain ⟨_, ⟨k, hk, rfl⟩, hka⟩ := exists_lt_of_csInf_lt hne ha
  have hk' : 0 < k := hk
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk'
  have ht : Tendsto (fun n : ℕ => u k / k + u k / n) atTop (𝓝 (u k / k)) := by
    simpa using (tendsto_const_nhds (x := u k / k)).add
      ((tendsto_const_nhds (x := u k)).div_atTop tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 1, ht.eventually (gt_mem_nhds hka)] with n hn hlt
  refine lt_of_le_of_lt ?_ hlt
  let q := n / k
  have hmul : q*k ≤ n := Nat.div_mul_le_self n k
  have hbound : n ≤ (q+1)*k := by
    rw [add_mul, one_mul, mul_comm q]
    have hdiv := Nat.mod_add_div n k
    have hmod := Nat.mod_lt n hk'
    unfold q
    omega
  have hq : (q : ℝ) ≤ (n : ℝ) / k := (le_div_iff₀ hkR).mpr (by exact_mod_cast hmul)
  have hest := (hu hbound).trans (multiples h hk' (Nat.succ_pos q))
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
  apply (div_le_iff₀ hnR).mpr
  calc
    u n ≤ ((q+1 : ℕ) : ℝ) * u k := hest
    _ ≤ ((n : ℝ) / k + 1) * u k := by
      push_cast
      exact mul_le_mul_of_nonneg_right (add_le_add_left hq _) (hp k)
    _ = (u k / k + u k / n) * n := by field_simp

lemma interpolate {f : ℕ → ℝ} (hf : Monotone f) (hp : ∀ n, 0 ≤ f n)
    {L : ℝ} (ht : Tendsto (fun k : ℕ => f (2^k) / k) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => f n / Real.log n) atTop (𝓝 (L / Real.log 2)) := by
  let j := Nat.log 2
  have hj : Tendsto j atTop atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [eventually_ge_atTop (2^k)] with n hn
    exact Nat.le_log_of_pow_le (by decide) hn
  have hj' : Tendsto (fun n => j n + 1) atTop atTop := (tendsto_add_atTop_nat 1).comp hj
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht' : Tendsto (fun n => ((j n + 1 : ℕ) : ℝ) / j n) atTop (𝓝 1) := by
    have hratio : Tendsto (fun n => 1 + (j n : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hj))
    refine hratio.congr' ?_
    filter_upwards [hj.eventually (eventually_ge_atTop 1)] with n hn
    have hn' : (0 : ℝ) < j n := by exact_mod_cast (show 0 < j n from hn)
    rw [Nat.cast_add, Nat.cast_one, add_div, div_self hn'.ne', one_div]
  have hlow : Tendsto (fun n => f (2^j n) / (((j n + 1 : ℕ) : ℝ) * Real.log 2))
      atTop (𝓝 (L / Real.log 2)) := by
    have h := ((ht.comp hj).div ht' one_ne_zero).div_const (Real.log 2)
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [hj.eventually (eventually_ge_atTop 1)] with n hn
    have hn' : (0 : ℝ) < j n := by exact_mod_cast (show 0 < j n from hn)
    simp only [Pi.div_apply, Function.comp_apply]
    field_simp
  have hupp : Tendsto (fun n => f (2^(j n + 1)) / ((j n : ℝ) * Real.log 2))
      atTop (𝓝 (L / Real.log 2)) := by
    have h := ((ht.comp hj').mul ht').div_const (Real.log 2)
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [hj.eventually (eventually_ge_atTop 1)] with n hn
    have hn' : (0 : ℝ) < j n := by exact_mod_cast (show 0 < j n from hn)
    simp only [Function.comp_apply]
    field_simp
  refine hlow.squeeze' hupp ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n from hn)
    apply div_le_div₀ (hp n) (hf (Nat.pow_log_le_self 2 (by omega))) (Real.log_pos hn')
    rw [← Real.log_pow]
    exact Real.log_le_log (by linarith) (by exact_mod_cast
      (Nat.lt_pow_succ_log_self (show 1 < 2 by decide) n).le)
  · filter_upwards [eventually_ge_atTop 2, hj.eventually (eventually_ge_atTop 1)] with n hn hjn
    have hjR : (0 : ℝ) < j n := by exact_mod_cast (show 0 < j n from hjn)
    apply div_le_div₀ (hp _) (hf (Nat.lt_pow_succ_log_self (show 1 < 2 by decide) n).le)
      (mul_pos hjR hpos)
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast (Nat.pow_log_le_self 2 (show n ≠ 0 by omega)))

theorem main : H1 → H2 → OMA.R_Erdos162_erdos_162_R1_H2_R1.H2 := by
  intro hdel hprod α hα hhalf
  obtain ⟨K, hK, h⟩ := hprod α hα hhalf
  let f := fun n : ℕ => (F n α : ℝ)
  let u := fun m : ℕ => f (2^m) + 2*K*√m
  have hf : Monotone f := fun _ _ hmn => Nat.cast_le.mpr (mono_F α hmn)
  have hp : ∀ n, 0 ≤ f n := fun _ => Nat.cast_nonneg _
  have hu : Monotone u := by
    intro m n hmn
    exact add_le_add (hf (Nat.pow_le_pow_right (by decide) hmn))
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr hmn)) (by positivity))
  have hup : ∀ m, 0 ≤ u m := fun m => add_nonneg (hp _) (by positivity)
  have hpair : ∀ m n : ℕ, 0 < m → m ≤ n → n ≤ 2*m →
      f (2^(m+n)) ≤ f (2^m) + f (2^n) + K * √m := by
    intro m n hm hmn hn
    obtain ⟨k, c, hk, hbound, hbase⟩ := h m n hm hmn hn
    have he : F (2^(m+n)) α ≤ k := Nat.sInf_le ⟨c, lift_layer hdel hk hbase⟩
    exact le_trans (Nat.cast_le.mpr he) hbound
  obtain ⟨L, hlim⟩ := balanced_fekete hu hup (corrected (f := fun m => f (2^m)) hK hpair)
  have herr : Tendsto (fun m : ℕ => 2*K*√m / m) atTop (𝓝 0) := by
    simpa only [mul_div_assoc, Real.sqrt_div_self, mul_zero, Function.comp_apply] using
      (tendsto_const_nhds (x := 2*K)).mul (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  refine ⟨L / Real.log 2, interpolate hf hp ?_⟩
  have ht := hlim.sub herr
  rw [sub_zero] at ht
  exact ht.congr fun m => by simp only [u, add_div, add_sub_cancel_right]

end OMA.R_Erdos162_erdos_162_R1_H2_R1_H2_R1
