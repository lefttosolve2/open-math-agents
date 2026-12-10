import OMAStatements.S_mo_480048

open OMA.S_mo_480048
open CategoryTheory CategoryTheory.Limits Filter
open scoped BigOperators Topology

namespace OMA.P_mo_480048

lemma zero_single : IsZero Obj.singleton := by
  rw [IsZero.iff_id_eq_zero]
  apply Subtype.ext
  funext x
  change x = (0 : Fin 1)
  exact @Subsingleton.elim (Fin 1) inferInstance x 0

lemma pair_ne : 𝟙 Obj.pair ≠ 0 := by
  intro h
  have he := congrArg (fun f : BasedHom Obj.pair Obj.pair => f.val 1) h
  change (1 : Fin 2) = 0 at he
  exact (by decide : (1 : Fin 2) ≠ 0) he

lemma pair_cases (f : Obj.pair ⟶ Obj.pair) : f = 0 ∨ f = 𝟙 Obj.pair := by
  change BasedHom Obj.pair Obj.pair at f
  have h : f.val 1 = 0 ∨ f.val 1 = 1 := by
    generalize f.val 1 = x
    change Fin 2 at x
    change x = (0 : Fin 2) ∨ x = 1
    fin_cases x <;> decide
  rcases h with h | h
  · left
    apply Subtype.ext
    funext x
    change Fin 2 at x
    fin_cases x
    · exact f.property
    · exact h
  · right
    apply Subtype.ext
    funext x
    change Fin 2 at x
    fin_cases x
    · exact f.property
    · exact h

lemma pair_simple : Simple Obj.pair := by
  constructor
  intro Y f hf
  constructor
  · intro hi hz
    letI := hi
    exact pair_ne ((IsZero.iff_id_eq_zero Obj.pair).mp (IsZero.of_epi_eq_zero f hz))
  · intro hn
    cases Y with
    | singleton => exact (hn (zero_single.eq_zero_of_src f)).elim
    | pair =>
      rcases pair_cases f with h | h
      · exact (hn h).elim
      · rw [h]
        infer_instance

lemma card_pair : Fintype.card (Obj.pair ⟶ Obj.pair) = 2 := by
  decide +kernel

lemma chain_bound (D : Type) [Category D] [Fintype D]
    [∀ X Y : D, Fintype (X ⟶ Y)] (B : ℕ) (hc : Fintype.card D ≤ B)
    (hh : ∀ X Y : D, Fintype.card (X ⟶ Y) ≤ B) (n : ℕ) :
    chainCount D n ≤ B ^ (n + 1) * B ^ n := by
  classical
  unfold chainCount
  calc
    _ ≤ ∑ X : Fin (n + 1) → D, B ^ n := by
      apply Finset.sum_le_sum
      intro X _
      calc
        _ ≤ ∏ j : Fin n, B := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => hh _ _)
        _ = _ := by simp
    _ = Fintype.card D ^ (n + 1) * B ^ n := by simp [Fintype.card_fun, nsmul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc _)

lemma small_s (D : Type) [Category D] [Fintype D]
    [∀ X Y : D, Fintype (X ⟶ Y)] :
    ∃ s : ℝ, 0 < s ∧ Summable (noguchiTerms D s) ∧ eulerFactor s ≠ noguchi D s := by
  classical
  let M : ℕ := Finset.univ.sup (fun p : D × D => Fintype.card (p.1 ⟶ p.2))
  let B : ℕ := Fintype.card D + M + 1
  have hB : 0 < (B : ℝ) := by exact_mod_cast (show 0 < B by dsimp [B]; omega)
  have hc : Fintype.card D ≤ B := by dsimp [B]; omega
  have hh (X Y : D) : Fintype.card (X ⟶ Y) ≤ B := by
    have h : Fintype.card (X ⟶ Y) ≤ M := Finset.le_sup (f := fun p : D × D => Fintype.card (p.1 ⟶ p.2)) (Finset.mem_univ (X,Y))
    dsimp [B]
    omega
  have hcont : ContinuousAt (fun s : ℝ => 1 - (2 : ℝ) ^ (-s)) 0 :=
    continuousAt_const.sub ((Real.continuous_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).continuousAt.comp continuousAt_id.neg)
  have hev : ∀ᶠ s : ℝ in 𝓝 0, 1 - (2 : ℝ) ^ (-s) < (Real.exp (2 * B))⁻¹ :=
    hcont.eventually_lt continuousAt_const (by simp; positivity)
  obtain ⟨ε, he, hε⟩ := Metric.eventually_nhds_iff.mp hev
  let s : ℝ := min ε (1 / (2 * (B : ℝ)^2)) / 2
  have hs : 0 < s := by dsimp [s]; positivity
  have hsε : s < ε := by
    dsimp [s]
    linarith [min_le_left ε (1 / (2 * (B : ℝ)^2))]
  have hsB : s ≤ 1 / (2 * (B : ℝ)^2) := by
    dsimp [s]
    have h : 0 < 1 / (2 * (B : ℝ)^2) := by positivity
    linarith [min_le_right ε (1 / (2 * (B : ℝ)^2))]
  have hsB' : (B : ℝ)^2 * s ≤ 1 / 2 := by
    have h := (le_div_iff₀ (show 0 < 2 * (B : ℝ)^2 by positivity)).mp hsB
    nlinarith
  have hn (m : ℕ) : 0 ≤ noguchiTerms D s m := by unfold noguchiTerms; positivity
  have hbound (m : ℕ) : noguchiTerms D s m ≤ (B : ℝ) * (1 / 2 : ℝ)^m := by
    have hcount : (chainCount D (m + 1) : ℝ) ≤ (B : ℝ)^((m + 1) + 1) * (B : ℝ)^(m + 1) := by
      exact_mod_cast chain_bound D B hc hh (m + 1)
    unfold noguchiTerms
    calc
      _ ≤ (chainCount D (m + 1) : ℝ) * s^(m + 1) :=
        mul_le_mul_of_nonneg_right (div_le_self (by positivity) (by exact_mod_cast (Nat.succ_pos m))) (by positivity)
      _ ≤ ((B : ℝ)^((m + 1) + 1) * (B : ℝ)^(m + 1)) * s^(m + 1) :=
        mul_le_mul_of_nonneg_right hcount (by positivity)
      _ = (B : ℝ) * ((B : ℝ)^2 * s)^(m + 1) := by rw [pow_succ _ (m+1), mul_pow, ← pow_mul, two_mul, pow_add]; ring
      _ ≤ (B : ℝ) * (1 / 2 : ℝ)^(m + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsB' _) hB.le
      _ ≤ _ := by
        rw [pow_succ]
        nlinarith [show 0 ≤ (B : ℝ) * (1 / 2 : ℝ)^m by positivity]
  have hg : Summable (fun m : ℕ => (B : ℝ) * (1 / 2 : ℝ)^m) := summable_geometric_two.mul_left _
  have hsum := Summable.of_nonneg_of_le hn hbound hg
  have hts := hsum.tsum_le_tsum hbound hg
  rw [tsum_mul_left, tsum_geometric_two] at hts
  have hz : noguchi D s ≤ Real.exp (2 * B) := by
    unfold noguchi
    apply Real.exp_le_exp.mpr
    linarith
  have hd := hε (show dist s 0 < ε by rw [Real.dist_eq, sub_zero, abs_of_pos hs]; exact hsε)
  have hp : 0 < 1 - (2 : ℝ)^(-s) := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have hlt : Real.exp (2 * B) < eulerFactor s := by
    unfold eulerFactor
    rw [card_pair]
    push_cast
    have h := (inv_lt_inv₀ (inv_pos.mpr (Real.exp_pos (2 * B))) hp).2 hd
    simpa using h
  exact ⟨s, hs, hsum, (ne_of_lt (hz.trans_lt hlt)).symm⟩

end OMA.P_mo_480048

open OMA.P_mo_480048

theorem OMA.solution : type_of% @OMA.S_mo_480048.main := by
  refine ⟨zero_single, ?_, card_pair, ?_, small_s⟩
  · intro X
    cases X
    · exact ⟨fun h => (h.not_isZero _ zero_single).elim, fun h => by cases h⟩
    · exact ⟨fun _ => rfl, fun _ => pair_simple⟩
  · apply Functor.IsLocalization.for_id
    intro X Y f h
    change X ≠ Obj.pair ∧ Y ≠ Obj.pair at h
    cases X <;> cases Y
    · exact zero_single.isIso zero_single f
    · exact (h.2 rfl).elim
    · exact (h.1 rfl).elim
    · exact (h.1 rfl).elim
