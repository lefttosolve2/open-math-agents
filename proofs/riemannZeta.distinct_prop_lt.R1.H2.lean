import OMAReductions.R_riemannZeta_distinct_prop_lt_R1

open scoped BigOperators
open Set Real

namespace OMA.Z

noncomputable def c : ℝ := 1 / sqrt 2

noncomputable def K (x : ℝ) : ℝ :=
  (sinc (pi * x - c) + sinc (pi * x + c)) / (2 * sinc c)

lemma c_pos : 0 < c := by unfold c; positivity

lemma c_lt : c < pi / 2 := by
  have hs : 0 < sqrt 2 := by positivity
  have : c < 1 := (div_lt_one hs).2 (by nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)])
  linarith [pi_gt_three]

noncomputable def beta : ℝ := c * tan c

lemma zero_tan {x : ℝ} (hx : K x = 0) :
    pi * x ≠ 0 ∧ cos (pi * x) ≠ 0 ∧ tan (pi * x) = beta / (pi * x) := by
  have hcos : 0 < cos c := cos_pos_of_mem_Ioo ⟨by linarith [c_pos, pi_pos], c_lt⟩
  have hsinc : 0 < sinc c := by
    rw [sinc_of_ne_zero c_pos.ne']
    exact div_pos (sin_pos_of_pos_of_lt_pi c_pos (by linarith [c_lt, pi_pos])) c_pos
  have hsum : sinc (pi * x - c) + sinc (pi * x + c) = 0 :=
    (div_eq_zero_iff.mp hx).resolve_right (mul_pos two_pos hsinc).ne'
  have sm : ∀ t : ℝ, sinc t * t = sin t := fun t => by
    by_cases ht : t = 0
    · simp [ht]
    · rw [sinc_of_ne_zero ht, div_mul_cancel₀ _ ht]
  have hp : sin (pi * x - c) * (pi * x + c) + sin (pi * x + c) * (pi * x - c) = 0 := by
    calc _ = (sinc (pi * x - c) + sinc (pi * x + c)) * (pi * x - c) * (pi * x + c) := by
          rw [← sm (pi * x - c), ← sm (pi * x + c)]; ring
      _ = 0 := by rw [hsum]; ring
  have he : pi * x * sin (pi * x) = beta * cos (pi * x) := by
    have h1 : pi * x * sin (pi * x) * cos c = c * cos (pi * x) * sin c := by
      rw [sin_sub, sin_add] at hp; nlinarith
    unfold beta; rw [tan_eq_sin_div_cos]; field_simp [hcos.ne']; nlinarith
  have hb : 0 < beta := mul_pos c_pos (tan_pos_of_pos_of_lt_pi_div_two c_pos c_lt)
  have ht : pi * x ≠ 0 := by intro h; rw [h, sin_zero, cos_zero] at he; nlinarith
  have hc : cos (pi * x) ≠ 0 := by
    intro h
    have hs : sin (pi * x) = 0 := (mul_eq_zero.mp (by simpa [h] using he)).resolve_left ht
    have := sin_sq_add_cos_sq (pi * x); simp [h, hs] at this
  refine ⟨ht, hc, ?_⟩
  rw [tan_eq_sin_div_cos]; exact (div_eq_div_iff hc ht).2 (by nlinarith)

lemma uniform_energy : ∃ η : ℝ, 0 < η ∧ ∀ u v w : ℝ,
    |u - v| ≤ 100 → |v - w| ≤ 100 → η ≤ K (u - v) ^ 2 + K (v - w) ^ 2 + K (u - w) ^ 2 := by
  have hK : Continuous K := by
    unfold K
    exact ((continuous_sinc.comp ((continuous_const.mul continuous_id).sub continuous_const)).add
      (continuous_sinc.comp ((continuous_const.mul continuous_id).add continuous_const))).div_const _
  let E : ℝ × ℝ → ℝ := fun p => K p.1 ^ 2 + K p.2 ^ 2 + K (p.1 + p.2) ^ 2
  have hE : Continuous E :=
    (((hK.comp continuous_fst).pow 2).add ((hK.comp continuous_snd).pow 2)).add
      ((hK.comp (continuous_fst.add continuous_snd)).pow 2)
  have hpos : ∀ x y : ℝ, 0 < K x ^ 2 + K y ^ 2 + K (x + y) ^ 2 := by
    intro x y; by_contra h
    have hle := le_of_not_gt h
    have hx0 : K x = 0 := by nlinarith [sq_nonneg (K x), sq_nonneg (K y), sq_nonneg (K (x + y))]
    have hy0 : K y = 0 := by nlinarith [sq_nonneg (K x), sq_nonneg (K y), sq_nonneg (K (x + y))]
    have hz0 : K (x + y) = 0 := by nlinarith [sq_nonneg (K x), sq_nonneg (K y), sq_nonneg (K (x + y))]
    obtain ⟨ht, hct, htan⟩ := zero_tan hx0
    obtain ⟨hs, hcs, hsan⟩ := zero_tan hy0
    obtain ⟨hu, hcu, huan⟩ := zero_tan hz0
    rw [mul_add] at hu hcu huan
    have hadd : tan (pi * x) + tan (pi * y) = tan (pi * x + pi * y) * (1 - tan (pi * x) * tan (pi * y)) := by
      simp only [tan_eq_sin_div_cos]; field_simp [hct, hcs, hcu]; rw [sin_add, cos_add]
    rw [htan, hsan, huan] at hadd
    have hb : 0 < beta := mul_pos c_pos (tan_pos_of_pos_of_lt_pi_div_two c_pos c_lt)
    have hpoly : beta * ((pi * x) ^ 2 + (pi * x) * (pi * y) + (pi * y) ^ 2 + beta ^ 2) = 0 := by
      field_simp [ht, hs, hu] at hadd; nlinarith
    have := (mul_eq_zero.mp hpoly).resolve_left hb.ne'
    nlinarith [sq_nonneg (pi * x + pi * y), sq_nonneg (pi * x), sq_nonneg (pi * y), sq_pos_of_pos hb]
  obtain ⟨η, hη, hbound⟩ := (isCompact_Icc.prod isCompact_Icc).exists_forall_le'
    (f := E) (s := Icc (-100 : ℝ) 100 ×ˢ Icc (-100 : ℝ) 100) hE.continuousOn fun p _ => hpos p.1 p.2
  refine ⟨η, hη, fun u v w huv hvw => ?_⟩
  have hb := hbound (u - v, v - w) ⟨abs_le.mp huv, abs_le.mp hvw⟩
  dsimp [E] at hb
  simpa only [show u - v + (v - w) = u - w by ring] using hb

lemma group_fibers {X B : Type*} [Fintype X] [Fintype B] (f : X → B) :
    ∃ (n : ℕ) (q : Fin n → Fin 3 → X),
      Function.Injective (fun p : Fin n × Fin 3 => q p.1 p.2) ∧
      (∀ i j k, f (q i j) = f (q i k)) ∧ Fintype.card X ≤ 3 * n + 2 * Fintype.card B := by
  classical
  let C : B → Type _ := fun b => {x : X // f x = b}
  let I := (b : B) × Fin (Fintype.card (C b) / 3)
  let pick (i : I) (j : Fin 3) : C i.1 :=
    (Fintype.equivFin (C i.1)).symm ⟨3 * i.2.val + j.val, by have := i.2.isLt; have := j.isLt; omega⟩
  let q (i : I) (j : Fin 3) : X := (pick i j).1
  have hf (i : I) (j : Fin 3) : f (q i j) = i.1 := (pick i j).2
  have hq : Function.Injective (fun p : I × Fin 3 => q p.1 p.2) := by
    rintro ⟨⟨b, i⟩, j⟩ ⟨⟨b', i'⟩, j'⟩ h
    have hb : b = b' := (hf ⟨b, i⟩ j).symm.trans ((congrArg f h).trans (hf ⟨b', i'⟩ j'))
    subst b'
    have hv := congrArg (fun z => (Fintype.equivFin (C b) z).val) (Subtype.ext h : pick ⟨b, i⟩ j = pick ⟨b, i'⟩ j')
    simp only [pick, Equiv.apply_symm_apply] at hv
    have hi : i = i' := Fin.ext (by omega)
    have hj : j = j' := Fin.ext (by omega)
    subst i'; subst j'; rfl
  have hcount : Fintype.card X ≤ 3 * Fintype.card I + 2 * Fintype.card B := by
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f), Fintype.card_sigma,
      show Fintype.card I = ∑ b, Fintype.card (C b) / 3 by simp [I], Finset.mul_sum]
    calc ∑ b, Fintype.card (C b) ≤ ∑ b, (3 * (Fintype.card (C b) / 3) + 2) :=
          Finset.sum_le_sum fun b _ => by omega
      _ = _ := by simp [Finset.sum_add_distrib, Nat.mul_comm]
  refine ⟨Fintype.card I, fun i j => q ((Fintype.equivFin I).symm i) j, ?_,
    fun i j k => (hf _ _).trans (hf _ _).symm, hcount⟩
  intro p p' he
  have he' := hq he
  exact Prod.ext ((Fintype.equivFin I).symm.injective (congrArg Prod.fst he')) (congrArg Prod.snd he')

end OMA.Z

theorem OMA.solution : OMA.R_riemannZeta_distinct_prop_lt_R1.H2 := by
  classical
  obtain ⟨η, hη, henergy⟩ := OMA.Z.uniform_energy
  refine ⟨η / 16, by positivity, 100, fun Y a hm hY => ?_⟩
  let B := Y.card / 25 + 1
  have htop : (4 : ℝ) * Y.card < 100 * (B : ℝ) := by
    exact_mod_cast (show 4 * Y.card < 100 * B by dsimp [B]; omega)
  let bucket (y : Y) : Fin B := ⟨⌊((y : ℝ) - a) / 100⌋₊, by
    apply (Nat.floor_lt (div_nonneg (sub_nonneg.mpr (hY y y.2).1) (by norm_num : (0 : ℝ) ≤ 100))).2
    have hy := (hY y y.2).2
    apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 100)).2
    nlinarith⟩
  obtain ⟨n, q, hq, hb, hcount⟩ := OMA.Z.group_fibers bucket
  have hd : ∀ i j k, |(q i j : ℝ) - (q i k : ℝ)| ≤ 100 := by
    intro i j k
    have he : ⌊((q i j : ℝ) - a) / 100⌋₊ = ⌊((q i k : ℝ) - a) / 100⌋₊ := congrArg Fin.val (hb i j k)
    have hjlo := Nat.floor_le (div_nonneg (sub_nonneg.mpr (hY _ (q i j).2).1) (by norm_num : (0 : ℝ) ≤ 100))
    have hklo := Nat.floor_le (div_nonneg (sub_nonneg.mpr (hY _ (q i k).2).1) (by norm_num : (0 : ℝ) ≤ 100))
    have hjhi := Nat.lt_floor_add_one (((q i j : ℝ) - a) / 100)
    have hkhi := Nat.lt_floor_add_one (((q i k : ℝ) - a) / 100)
    rw [he] at hjlo hjhi
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨n, fun i j => (q i j).1, fun i j => (q i j).2, fun p p' he => hq (Subtype.ext he), hd, ?_⟩
  have hn : Y.card ≤ 4 * n := by simp only [Fintype.card_coe, Fintype.card_fin] at hcount; dsimp [B] at hcount; omega
  have hs : (n : ℝ) * η ≤ ∑ i, (OMA.Z.K ((q i 0 : ℝ) - q i 1) ^ 2 +
      OMA.Z.K ((q i 1 : ℝ) - q i 2) ^ 2 + OMA.Z.K ((q i 0 : ℝ) - q i 2) ^ 2) := by
    calc (n : ℝ) * η = ∑ _i : Fin n, η := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => henergy _ _ _ (hd i 0 1) (hd i 1 2)
  have hn' : (Y.card : ℝ) ≤ 4 * n := by exact_mod_cast hn
  nlinarith [mul_le_mul_of_nonneg_left hn' hη.le]
