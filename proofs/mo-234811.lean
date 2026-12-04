import OMAStatements.S_mo_234811

namespace OMA.X_mo_234811

open Finset

def geom (t : ℝ) (k : ℕ) : ℝ := ∑ i ∈ range k, t ^ i

def truncGeom (t : ℝ) (k : ℕ) : ℝ := ∑ i ∈ range k, geom t i

lemma geom_id (t : ℝ) (k : ℕ) : (t - 1) * geom t k = t^k - 1 := by
  induction k with
  | zero => simp [geom]
  | succ k ih =>
    rw [geom, sum_range_succ, ← geom, mul_add, ih, pow_succ]
    ring

lemma truncGeom_id (t : ℝ) (k : ℕ) : (t - 1) * truncGeom t k = geom t k - k := by
  unfold truncGeom
  rw [Finset.mul_sum]
  simp_rw [geom_id]
  simp [Finset.sum_sub_distrib, geom]

lemma geom_nonneg {t : ℝ} (ht : 0 ≤ t) (k : ℕ) : 0 ≤ geom t k := by
  exact Finset.sum_nonneg fun _ _ => pow_nonneg ht _

lemma truncGeom_bound {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    truncGeom t k ≤ (k : ℝ) * geom t k := by
  unfold truncGeom
  calc
    _ ≤ ∑ _ ∈ range k, geom t k := Finset.sum_le_sum fun i hi => by
      exact Finset.sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_of_lt (mem_range.mp hi)))
        (fun j _ _ => pow_nonneg ht _)
    _ = _ := by simp

-- A global supporting line for x times a power, obtained by two geometric-sum identities.
lemma tangent {t μ a : ℝ} (ht : 0 ≤ t) (hμ : 0 ≤ μ) {k : ℕ}
    (ha : μ * k ≤ a) :
    (μ + a * (1 - t)) * t^k ≤ μ + (μ * k - a) * (t - 1) := by
  have hle : μ * truncGeom t k ≤ a * geom t k := by
    calc
      _ ≤ μ * (k * geom t k) :=
        mul_le_mul_of_nonneg_left (truncGeom_bound ht k) hμ
      _ = (μ * k) * geom t k := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right ha (geom_nonneg ht k)
  have H := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (t-1)) (sub_nonpos.mpr hle)
  have H1 := geom_id t k
  have H2 := truncGeom_id t k
  linarith only [H, show
    (μ + a * (1-t)) * t^k - (μ + (μ * k - a) * (t-1)) =
      (t-1)^2 * (μ * truncGeom t k - a * geom t k) by
        linear_combination (μ-a*(t-1)) * (-H1) - (t-1)*μ*H2]

lemma unif_sum_bound {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) {k : ℕ} (hk : k + 1 ≤ s.card) :
    let T := ∑ i ∈ s, w i
    ∑ i ∈ s, w i * (T - w i)^k ≤ T * (T - T / s.card)^k := by
  classical
  dsimp
  let T := ∑ i ∈ s, w i
  change ∑ i ∈ s, w i * (T - w i)^k ≤ T * (T - T / s.card)^k
  rcases k with _ | k
  · simp [T]
  have hT : 0 ≤ T := Finset.sum_nonneg hw
  by_cases hTz : T = 0
  · have hwz : ∀ i ∈ s, w i = 0 := fun i hi =>
      le_antisymm (hTz ▸ Finset.single_le_sum hw hi) (hw i hi)
    rw [hTz]
    rw [Finset.sum_eq_zero (fun i hi => by rw [hwz i hi]; simp)]
    simp
  have hTp : 0 < T := lt_of_le_of_ne hT (Ne.symm hTz)
  let M : ℝ := s.card
  have hm : (k:ℝ) + 2 ≤ M := by
    have hk' : k+2 ≤ s.card := by omega
    change (k:ℝ)+2 ≤ (s.card:ℝ)
    exact_mod_cast hk'
  have hM : 0 < M := by linarith
  let μ : ℝ := 1/M
  let a : ℝ := 1-μ
  have hμ : 0 ≤ μ := by positivity
  have ha : 0 < a := by
    dsimp [a, μ]
    have hM' : 1 < M := by linarith
    linarith [(div_lt_one hM).mpr hM']
  let y (i : ι) := (T - w i)/(T*a)
  have hy (i : ι) (hi : i ∈ s) : 0 ≤ y i :=
    div_nonneg (sub_nonneg.mpr (Finset.single_le_sum hw hi)) (mul_nonneg hT ha.le)
  have hsum : ∑ i ∈ s, (y i - 1) = 0 := by
    simp only [y, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    change (M*T-T)/(T*a)-M=0
    apply sub_eq_zero.mpr
    apply (div_eq_iff (mul_ne_zero hTp.ne' ha.ne')).2
    have hMa : M*a=M-1 := by
      dsimp [a, μ]
      field_simp
    linear_combination -T*hMa
  have hμM : μ * (k+1:ℕ) ≤ a := by
    dsimp [a, μ]
    rw [one_div, inv_mul_eq_div]
    apply (le_sub_iff_add_le).2
    rw [← one_div M]
    rw [← add_div, div_le_one hM]
    push_cast
    linarith
  have hTay (i : ι) : T*a * y i = T - w i := by
    dsimp [y]
    field_simp
  have hw_eq (i : ι) : w i = T * (μ + a * (1 - y i)) := by
    have he := hTay i
    dsimp [a] at *
    linear_combination he
  have h := Finset.sum_le_sum (s := s) (fun i hi => tangent (hy i hi) hμ hμM)
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul] at h
  have hMμ : M * μ = 1 := by dsimp [μ]; field_simp
  change ∑ i ∈ s, (μ + a * (1 - y i)) * y i^(k+1) ≤ M * μ at h
  rw [hMμ] at h
  have hs :
      ∑ i ∈ s, w i * (T - w i)^(k+1) =
        T * (T*a)^(k+1) * ∑ i ∈ s, (μ + a*(1-y i)) * y i^(k+1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hTay i, mul_pow]
    conv_lhs => lhs; rw [hw_eq i]
    ring
  rw [hs, show T - T/(s.card:ℝ) = T*a by dsimp [a, μ, M]; ring]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ T * (T*a)^(k+1))

end OMA.X_mo_234811

namespace OMA.X_mo_234811

open Finset Set Module
noncomputable section

abbrev F := ZMod 2

lemma field_two (x : F) : x = 0 ∨ x = 1 := by
  exact (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) x

variable {V : Type} [AddCommGroup V] [Module F V]

lemma span_two (v x : V) : x ∈ F ∙ v ↔ x = 0 ∨ x = v := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    rcases field_two a with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, zero_smul _ _⟩
    · exact ⟨1, one_smul _ _⟩

lemma cons_indep_quot {k : ℕ} (v : V) (u : Fin k → V) :
    LinearIndependent F (Fin.cons v u) ↔
      v ≠ 0 ∧ LinearIndependent F ((F ∙ v).mkQ ∘ u) := by
  constructor
  · intro h
    refine ⟨by simpa using h.ne_zero 0, ?_⟩
    apply Fintype.linearIndependent_iff.mpr
    intro g hg i
    have hQ : (F ∙ v).mkQ (∑ j, g j • u j) = 0 := by
      simpa only [map_sum, map_smul, Function.comp_apply] using hg
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
      ((Submodule.Quotient.mk_eq_zero (F ∙ v)).mp hQ)
    have hh : ∑ j, ((Fin.cons (-a) g : Fin (k+1) → F) j) • ((Fin.cons v u : Fin (k+1) → V) j) = 0 := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, neg_smul]
      rw [← ha, neg_add_cancel]
    simpa using Fintype.linearIndependent_iff.mp h _ hh i.succ
  · rintro ⟨hv, h⟩
    apply Fintype.linearIndependent_iff.mpr
    intro g hg
    have hvQ : (F ∙ v).mkQ v = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_span_singleton_self v)
    rw [Fin.sum_univ_succ] at hg
    simp only [Fin.cons_zero, Fin.cons_succ] at hg
    have hQ := congrArg (F ∙ v).mkQ hg
    simp only [map_add, map_smul, map_sum, hvQ, smul_zero, zero_add, map_zero] at hQ
    have hz : ∀ i : Fin k, g i.succ = 0 := Fintype.linearIndependent_iff.mp h _ hQ
    have h0 : g 0 = 0 := by
      simp only [hz, zero_smul, Finset.sum_const_zero, add_zero] at hg
      exact (smul_eq_zero.mp hg).resolve_right hv
    exact Fin.cases h0 hz

def pushWeights {I X : Type} [Fintype I] (f : I → X) (w : I → ℝ) (x : X) : ℝ := by
  classical
  exact ∑ i ∈ univ.filter (fun i => f i = x), w i

lemma pushWeights_nonneg {I X : Type} [Fintype I] (f : I → X) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (x : X) : 0 ≤ pushWeights f w x := by
  exact Finset.sum_nonneg fun i _ => hw i

lemma tuple_push {I X : Type} [Fintype I] [Fintype X]
    (f : I → X) (w : I → ℝ) {k : ℕ} (P : (Fin k → X) → Prop) :
    (by classical exact ∑ x : Fin k → I, if P (f ∘ x) then ∏ i, w (x i) else (0:ℝ)) =
      (by classical exact ∑ y : Fin k → X, if P y then ∏ i, pushWeights f w (y i) else (0:ℝ)) := by
  classical
  rw [← Finset.sum_fiberwise univ (fun x : Fin k → I => f ∘ x)]
  apply Finset.sum_congr rfl
  intro y _
  have hf : (univ.filter (fun x : Fin k → I => f ∘ x = y)) =
      Fintype.piFinset (fun i => univ.filter (fun j => f j = y i)) := by
    ext x
    simp [Fintype.mem_piFinset, funext_iff, Function.comp_apply]
  by_cases hP : P y
  · rw [if_pos hP]
    calc
      _ = ∑ x ∈ univ.filter (fun x : Fin k → I => f ∘ x = y), ∏ i, w (x i) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [(Finset.mem_filter.mp hx).2, if_pos hP]
      _ = _ := by
        rw [hf]
        exact (Finset.prod_univ_sum _ (fun _ i => w i)).symm
  · rw [if_neg hP]
    exact Finset.sum_eq_zero fun x hx => by rw [(Finset.mem_filter.mp hx).2, if_neg hP]

def mass (V : Type) [AddCommGroup V] [Module F V] [Fintype V]
    (k : ℕ) (w : V → ℝ) : ℝ := by
  classical
  exact ∑ v : Fin k → V, if LinearIndependent F v then ∏ i, w (v i) else 0

lemma mass_nonneg [Fintype V] {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (k : ℕ) :
    0 ≤ mass V k w := by
  classical
  exact Finset.sum_nonneg fun v _ => by
    split_ifs
    · exact Finset.prod_nonneg (fun i _ => hw (v i))
    · rfl

lemma mass_zero [Fintype V] (w : V → ℝ) : mass V 0 w = 1 := by
  classical
  simp [mass]

def nonzeroWeight (V : Type) [AddCommGroup V] [Fintype V] (w : V → ℝ) : ℝ := by
  classical
  exact ∑ u ∈ univ.erase (0:V), w u

lemma pushWeights_total_quot [Fintype V] (w : V → ℝ) {v : V} (hv : v ≠ 0) :
    @nonzeroWeight (V ⧸ (F ∙ v)) _ (Fintype.ofFinite _) (pushWeights (F ∙ v).mkQ w) =
      nonzeroWeight V w - w v := by
  classical
  letI : Fintype (V ⧸ (F ∙ v)) := Fintype.ofFinite _
  unfold nonzeroWeight
  unfold pushWeights
  rw [Finset.sum_fiberwise_eq_sum_filter (univ : Finset V)
    ((univ : Finset (V ⧸ (F ∙ v))).erase (0 : V ⧸ (F ∙ v)))
    (fun u : V => (F ∙ v).mkQ u) w]
  have h : (univ.filter (fun u : V => (F ∙ v).mkQ u ∈ univ.erase 0)) =
      (univ.erase (0:V)).erase v := by
    ext x
    simp [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, span_two, and_comm]
  rw [h, Finset.sum_erase_eq_sub (by simp [hv])]

lemma mass_succ [Fintype V] (w : V → ℝ) (k : ℕ) :
    mass V (k+1) w =
      (by
        classical
        exact ∑ v ∈ univ.erase (0:V), w v *
          @mass (V ⧸ (F ∙ v)) _ _ (Fintype.ofFinite _) k (pushWeights (F ∙ v).mkQ w)) := by
  classical
  unfold mass
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => V)), Fintype.sum_prod_type]
  have hterm (v : V) (u : Fin k → V) :
      (if LinearIndependent F (Fin.cons v u) then ∏ i, w ((Fin.cons v u : Fin (k+1) → V) i) else (0:ℝ)) =
        if v ≠ 0 then w v * (if LinearIndependent F ((F ∙ v).mkQ ∘ u) then ∏ i, w (u i) else 0)
        else 0 := by
    rw [cons_indep_quot, Fin.prod_univ_succ]
    by_cases hv : v = 0
    · simp [hv]
    · by_cases h : LinearIndependent F ((F ∙ v).mkQ ∘ u) <;> simp [hv, h]
  simp only [Fin.consEquiv_apply]
  change (∑ v : V, ∑ u : Fin k → V,
    if LinearIndependent F (Fin.cons v u) then ∏ i, w ((Fin.cons v u : Fin (k+1) → V) i) else 0) = _
  simp_rw [hterm]
  have h (v : V) : (∑ u : Fin k → V,
      if v ≠ 0 then w v * (if LinearIndependent F ((F ∙ v).mkQ ∘ u) then ∏ i, w (u i) else 0)
      else 0) =
      if v ≠ 0 then w v *
        @mass (V ⧸ (F ∙ v)) _ _ (Fintype.ofFinite _) k (pushWeights (F ∙ v).mkQ w)
      else 0 := by
    by_cases hv : v = 0
    · simp [hv]
    · simp only [hv, ne_eq, not_false_eq_true, if_true, ← Finset.mul_sum]
      unfold mass
      exact congrArg (w v * ·) (@tuple_push V (V ⧸ (F ∙ v)) _
        (Fintype.ofFinite _) (F ∙ v).mkQ w k (fun u => LinearIndependent F u))
  simp_rw [h]
  rw [← Finset.sum_filter]
  have H : (univ.filter fun v : V => v ≠ 0) = univ.erase (0:V) := by ext; simp
  rw [H]
  rfl

end
end OMA.X_mo_234811

namespace OMA.X_mo_234811
open Finset Module

noncomputable section

def nz (k : ℕ) : ℝ := 2^k-1

def ordered (k : ℕ) : ℝ := ∏ i : Fin k, ((2:ℝ)^k-(2:ℝ)^i.val)

def factorBound (k : ℕ) : ℝ := ordered k / (nz k)^k

lemma nz_succ (k : ℕ) : nz (k+1) = 2*nz k+1 := by
  simp [nz, pow_succ]
  ring

lemma nz_pos {k : ℕ} (hk : 0 < k) : 0 < nz k := by
  unfold nz
  exact sub_pos.mpr (one_lt_pow₀ (by norm_num) hk.ne')

lemma ordered_nonneg (k : ℕ) : 0 ≤ ordered k := by
  unfold ordered
  exact Finset.prod_nonneg fun i _ => sub_nonneg.mpr
    (pow_le_pow_right₀ (by norm_num) i.isLt.le)

lemma factorBound_nonneg (k : ℕ) : 0 ≤ factorBound k := by
  rcases k with _ | k
  · simp [factorBound, ordered]
  exact div_nonneg (ordered_nonneg _) (pow_nonneg (nz_pos (Nat.succ_pos k)).le _)

lemma ordered_succ (k : ℕ) : ordered (k+1) = nz (k+1) * (2:ℝ)^k * ordered k := by
  unfold ordered
  rw [Fin.prod_univ_succ]
  simp only [Fin.val_zero, pow_zero, Fin.val_succ]
  change nz (k + 1) * (∏ i : Fin k, ((2:ℝ)^(k+1)-(2:ℝ)^(i.val+1))) = _
  simp only [pow_succ]
  have h (i : Fin k) : (2:ℝ)^k * 2 - (2:ℝ)^i.val * 2 = 2 * ((2:ℝ)^k-(2:ℝ)^i.val) := by ring
  simp_rw [h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

lemma factorBound_succ (k : ℕ) :
    factorBound (k+1) = factorBound k * (1-1/nz (k+1))^k := by
  by_cases hk : k = 0
  · subst k
    norm_num [factorBound, ordered, nz, Fin.prod_univ_one]
  have hp : 0 < nz (k+1) := nz_pos (by omega)
  have hp' : 0 < nz k := nz_pos (Nat.pos_of_ne_zero hk)
  have he : 1-1/nz (k+1) = 2*nz k / nz (k+1) := by
    field_simp
    linarith [nz_succ k]
  rw [he, factorBound, factorBound, ordered_succ, div_pow, mul_pow, pow_succ (nz (k+1))]
  field_simp

lemma card_nonzero (V : Type) [AddCommGroup V] [Module F V] [Fintype V] :
    (by classical exact (univ.erase (0:V)).card) = 2^(finrank F V)-1 := by
  classical
  rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ,
    Module.card_eq_pow_finrank (K := F), ZMod.card]

lemma card_nonzero_real (V : Type) [AddCommGroup V] [Module F V] [Fintype V] :
    (by classical exact ((univ.erase (0:V)).card : ℝ)) = nz (finrank F V) := by
  classical
  rw [card_nonzero, Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num)), Nat.cast_pow]
  norm_num [nz]

-- Condition on the first nonzero vector and pass to the quotient by its line.
lemma mass_bound (k : ℕ) :
    ∀ (V : Type) [AddCommGroup V] [Module F V] [Fintype V],
      finrank F V = k → ∀ (w : V → ℝ), (∀ v, 0 ≤ w v) →
        mass V k w ≤ factorBound k * (nonzeroWeight V w)^k := by
  classical
  induction k with
  | zero =>
    intro V _ _ _ _ w _
    simp [mass_zero, factorBound, ordered]
  | succ k ih =>
    intro V _ _ _ hV w hw
    let T := nonzeroWeight V w
    have hI (v : V) (hv : v ≠ 0) : finrank F (V ⧸ (F ∙ v)) = k := by
      have H := Submodule.finrank_quotient_add_finrank (F ∙ v)
      rw [finrank_span_singleton hv, hV] at H
      omega
    rw [mass_succ]
    calc
      _ ≤ ∑ v ∈ univ.erase (0:V), w v * (factorBound k * (T-w v)^k) := by
        apply Finset.sum_le_sum
        intro v hv
        have hv' : v ≠ 0 := (Finset.mem_erase.mp hv).1
        have H := @ih (V ⧸ (F ∙ v)) _ _ (Fintype.ofFinite _) (hI v hv')
          (pushWeights (F ∙ v).mkQ w) (pushWeights_nonneg _ _ hw)
        rw [pushWeights_total_quot w hv'] at H
        exact mul_le_mul_of_nonneg_left H (hw v)
      _ = factorBound k * ∑ v ∈ univ.erase (0:V), w v * (T-w v)^k := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _
        ring
      _ ≤ factorBound k * (T*(T-T/nz (k+1))^k) := by
        have hC : k+1 ≤ (univ.erase (0:V)).card := by
          rw [card_nonzero, hV]
          have H : k+1 < 2^(k+1) := Nat.lt_pow_self (by norm_num)
          omega
        have H := unif_sum_bound (univ.erase (0:V)) w (fun v _ => hw v) hC
        rw [card_nonzero_real, hV] at H
        exact mul_le_mul_of_nonneg_left H (factorBound_nonneg _)
      _ = _ := by
        change factorBound k * (T * (T - T / nz (k + 1)) ^ k) =
          factorBound (k+1) * T^(k+1)
        rw [factorBound_succ]
        have H : T - T/nz (k+1) = T * (1-1/nz (k+1)) := by ring
        rw [H, mul_pow, pow_succ]
        ring

end
end OMA.X_mo_234811

namespace OMA.X_mo_234811

open Finset Module OMA.S_mo_234811

noncomputable section

variable {I V : Type} [Fintype I] [AddCommGroup V] [Module F V]

def infoFamily (c : I → V) (k : ℕ) : Set (Finset I) :=
  {s | s.card = k ∧ LinearIndependent F (fun j : s => c j)}

lemma li_image {k : ℕ} {c : I → V} {t : Fin k → I}
    (h : LinearIndependent F (c ∘ t)) :
    (by classical exact univ.image t) ∈ infoFamily c k := by
  classical
  have hi : Function.Injective t := (Function.Injective.of_comp h.injective)
  have he : (Finset.univ.image t : Set I) = Set.range t := by ext; simp
  refine ⟨by rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin], ?_⟩
  let e : Fin k ≃ (univ.image t : Finset I) := Equiv.ofBijective
    (fun j => ⟨t j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun _ _ h' => hi (congrArg Subtype.val h'), by
      rintro ⟨i, hi⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact ⟨j, rfl⟩⟩
  apply (linearIndependent_equiv e).1
  exact h

def imageInfo {k : ℕ} (c : I → V)
    (t : {t : Fin k → I // LinearIndependent F (c ∘ t)}) : infoFamily c k := by
  classical
  exact ⟨univ.image t.1, li_image t.2⟩

def infoFiberEquiv {k : ℕ} (c : I → V) (s : infoFamily c k) :
    {t : {t : Fin k → I // LinearIndependent F (c ∘ t)} // imageInfo c t = s} ≃
      (Fin k ≃ s.1) := by
  classical
  refine
    { toFun := fun t =>
        let ht : Finset.univ.image t.1.1 = s.1 := congrArg Subtype.val t.2
        Equiv.ofBijective (fun i => ⟨t.1.1 i, ht ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
          ⟨fun _ _ h => t.1.2.injective (congrArg (c ∘ Subtype.val) h), by
            rintro ⟨i, hi⟩
            rw [← ht] at hi
            obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi
            exact ⟨j, Subtype.ext hj⟩⟩
      invFun := fun e => ⟨⟨fun i => (e i).val, s.2.2.comp e e.injective⟩, ?_⟩
      left_inv := fun _ => rfl
      right_inv := fun e => Equiv.ext fun i => Subtype.ext rfl }
  apply Subtype.ext
  ext i
  simp only [imageInfo, mem_image, mem_univ, true_and]
  exact ⟨fun ⟨j, hj⟩ => hj ▸ (e j).property, fun hi => by
    obtain ⟨j, hj⟩ := e.surjective ⟨i, hi⟩
    exact ⟨j, congrArg Subtype.val hj⟩⟩

lemma ordered_info_card {k : ℕ} (c : I → V) :
    Nat.card {t : Fin k → I // LinearIndependent F (c ∘ t)} = (infoFamily c k).ncard * k.factorial := by
  classical
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (imageInfo (k := k) c)), Nat.card_eq_fintype_card,
    Fintype.card_sigma, ← Set.fintypeCard_eq_ncard]
  have h (s : infoFamily c k) :
      Fintype.card {t : {t : Fin k → I // LinearIndependent F (c ∘ t)} // imageInfo c t = s} =
      k.factorial := by
    rw [Fintype.card_congr (infoFiberEquiv c s), Fintype.card_equiv
      (Fintype.equivOfCardEq (by simp [s.2.1]) : Fin k ≃ s.1), Fintype.card_fin]
  simp_rw [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp

lemma natCard_as_sum {X : Type} [Fintype X] (P : X → Prop) :
    (Nat.card {x // P x} : ℝ) =
      (by classical exact ∑ x : X, if P x then (1:ℝ) else 0) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : P x <;> simp [h]

lemma count_as_mass [Fintype V] {k : ℕ} (c : I → V) :
    (Nat.card {t : Fin k → I // LinearIndependent F (c ∘ t)} : ℝ) =
      mass V k (pushWeights c (fun _ => 1)) := by
  classical
  unfold mass
  rw [natCard_as_sum]
  convert (tuple_push c (fun _ => 1) (fun u : Fin k → V => LinearIndependent F u)) using 1
  simp

lemma mass_const_on_nonzero [Fintype V] {k : ℕ} (hV : finrank F V = k)
    (w : V → ℝ) (q : ℝ) (hw : ∀ v, v ≠ 0 → w v = q) :
    mass V k w = ordered k * q^k := by
  classical
  have hcard : (Nat.card {t : Fin k → V // LinearIndependent F t} : ℝ) = ordered k := by
    rw [card_linearIndependent (K := F) (by omega : k ≤ finrank F V), hV]
    unfold ordered
    push_cast
    apply Finset.prod_congr rfl
    intro i _
    rw [ZMod.card, Nat.cast_sub (Nat.pow_le_pow_right (by norm_num : 0 < (2:ℕ)) i.isLt.le)]
    push_cast
    rfl
  rw [← hcard, natCard_as_sum, Finset.sum_mul]
  unfold mass
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : LinearIndependent F v
  · simp only [if_pos h, one_mul]
    simp [fun i => hw (v i) (h.ne_zero i)]
  · simp [h]

end
end OMA.X_mo_234811

namespace OMA.X_mo_234811

open Finset Module OMA.S_mo_234811

noncomputable section

abbrev Binary (k : ℕ) := Fin k → F

lemma pg_eq (k : ℕ) : pgBases k = ordered k / (k.factorial : ℝ) := by
  unfold pgBases ordered
  congr 1
  symm
  exact Fin.prod_univ_eq_prod_range (fun i => (2:ℝ)^k - (2:ℝ)^i) k

lemma mass_for_matrix {k n : ℕ} (G : Matrix (Fin k) (Fin n) F) :
    mass (Binary k) k (pushWeights G.transpose (fun _ => 1)) =
      (infoSets G : ℝ) * (k.factorial : ℝ) := by
  change mass (Binary k) k (pushWeights (fun j : Fin n => G.transpose j) (fun _ => 1)) = _
  rw [← count_as_mass (fun j : Fin n => G.transpose j)]
  have H := ordered_info_card (k := k) G.transpose
  change Nat.card {t : Fin k → Fin n // LinearIndependent F (G.transpose ∘ t)} =
    infoSets G * k.factorial at H
  exact_mod_cast H

set_option maxHeartbeats 1000000 in
lemma total_columns_le {k n : ℕ} (c : Fin n → Binary k) :
    nonzeroWeight (Binary k) (pushWeights c (fun _ => 1)) ≤ n := by
  classical
  letI : DecidableEq (Binary k) := Classical.decEq _
  let w : Binary k → ℝ := pushWeights c (fun _ => 1)
  have h : nonzeroWeight (Binary k) w ≤ ∑ u, w u := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun u _ _ =>
      pushWeights_nonneg _ _ (fun _ => zero_le_one) u)
  apply h.trans
  unfold w pushWeights
  have H := @Finset.sum_fiberwise (Fin n) (Binary k) ℝ _ (Classical.decEq _)
    _ univ c (fun _ => (1:ℝ))
  rw [H]
  simp

lemma info_upper {k n : ℕ} (G : Matrix (Fin k) (Fin n) F) :
    (infoSets G : ℝ) ≤ pgBases k * ((n : ℝ) / (2^k-1))^k := by
  have H := mass_bound k (Binary k) (by simp [Binary, finrank_pi])
    (pushWeights G.transpose (fun _ => 1)) (pushWeights_nonneg _ _ (fun _ => zero_le_one))
  rw [mass_for_matrix] at H
  have hT := total_columns_le G.transpose
  have hT0 : 0 ≤ nonzeroWeight (Binary k) (pushWeights G.transpose (fun _ => 1)) :=
    Finset.sum_nonneg fun _ _ => pushWeights_nonneg _ _ (fun _ => zero_le_one) _
  have hT' := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hT0 hT k) (factorBound_nonneg k)
  have Hn := H.trans hT'
  rw [pg_eq]
  change (infoSets G : ℝ) ≤ ordered k / (k.factorial : ℝ) * ((n:ℝ)/nz k)^k
  have he : ordered k / (k.factorial:ℝ) * ((n:ℝ)/nz k)^k =
      factorBound k * (n:ℝ)^k / (k.factorial:ℝ) := by
    rw [div_pow, factorBound]
    ring
  rwa [he, le_div_iff₀ (by positivity : 0 < (k.factorial:ℝ))]

lemma info_equality {k n q : ℕ} (hk : 0 < k) (hq : 0 < q)
    (hnq : n = (2^k-1)*q) :
    ∃ G : Matrix (Fin k) (Fin n) F, G.rank = k ∧
      (infoSets G : ℝ) = pgBases k * ((n : ℝ) / ((2:ℝ)^k-1))^k := by
  classical
  let V := Binary k
  let U : Finset V := univ.erase 0
  have hV : finrank F V = k := by simp [V, Binary, finrank_pi]
  have hU : U.card = 2^k-1 := by
    unfold U
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Module.card_eq_pow_finrank (K := F), hV, ZMod.card]
  let e : Fin n ≃ U × Fin q := Fintype.equivOfCardEq (by simp [hU, hnq])
  let c (i : Fin n) : V := (e i).1.val
  let G : Matrix (Fin k) (Fin n) F := Matrix.of fun i j => c j i
  have hg : G.transpose = c := rfl
  have hvRange (v : V) (hv : v ≠ 0) : v ∈ Set.range c := by
    let u : U := ⟨v, by simp [U, hv]⟩
    exact ⟨e.symm (u, ⟨0, hq⟩), by simp [c, u]⟩
  have hrank : G.rank = k := by
    rw [Matrix.rank_eq_finrank_span_cols]
    change finrank F (Submodule.span F (Set.range c)) = k
    have ht : Submodule.span F (Set.range c) = ⊤ := by
      apply top_unique
      intro v _
      rcases eq_or_ne v 0 with rfl | hv
      · exact Submodule.zero_mem _
      · exact Submodule.subset_span (hvRange v hv)
    rw [ht, finrank_top, hV]
  have he (v : V) (hv : v ≠ 0) : pushWeights c (fun _ => 1) v = q := by
    let u : U := ⟨v, by simp [U, hv]⟩
    let equiv : {j : Fin n // c j = v} ≃ Fin q :=
      { toFun := fun j => (e j.val).2
        invFun := fun j => ⟨e.symm (u, j), by simp [c, u]⟩
        left_inv := fun j => by
          apply Subtype.ext
          change e.symm (u, (e j.val).2) = j.val
          apply e.injective
          rw [e.apply_symm_apply]
          exact Prod.ext (Subtype.ext j.property.symm) rfl
        right_inv := fun j => by simp }
    have H := Fintype.card_congr equiv
    rw [Fintype.card_subtype, Fintype.card_fin] at H
    unfold pushWeights
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    convert H using 1
    congr 1
    ext j
    simp
  have H := mass_for_matrix G
  rw [hg, mass_const_on_nonzero hV _ (q : ℝ) he] at H
  have hN : (n:ℝ) / nz k = q := by
    have hk' : 1 ≤ (2:ℕ)^k := Nat.one_le_pow _ _ (by norm_num)
    have hnR : (n:ℝ) = nz k * q := by
      rw [hnq, Nat.cast_mul, Nat.cast_sub hk', Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, nz]
    rw [hnR, mul_div_cancel_left₀ _ (nz_pos hk).ne']
  refine ⟨G, hrank, ?_⟩
  rw [pg_eq]
  change (infoSets G : ℝ) = ordered k / (k.factorial:ℝ) * ((n:ℝ)/nz k)^k
  rw [hN, div_mul_eq_mul_div]
  exact (eq_div_iff (by positivity : (k.factorial:ℝ) ≠ 0)).2 H.symm

end
end OMA.X_mo_234811

open OMA.X_mo_234811 OMA.S_mo_234811 in
theorem OMA.solution : type_of% @OMA.S_mo_234811.main := by
  intro n k hk hkn
  constructor
  · intro G _
    exact info_upper G
  · rintro ⟨q, hq⟩
    have hq' : 0 < q := by
      by_contra! h
      have : q = 0 := by omega
      rw [this, mul_zero] at hq
      omega
    exact info_equality (by omega) hq' hq
