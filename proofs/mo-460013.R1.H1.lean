import OMAReductions.R_mo_460013_R1

namespace CircleWeights460013

open scoped BigOperators

noncomputable section

def phase (M : ℕ) : ℝ := Real.pi / (M : ℝ) / 2

def angle (M : ℕ) (i : Fin M) : ℝ := (Real.pi / (M : ℝ)) * i.val

def weight (M : ℕ) (i j : Fin M) : ℝ :=
  if i = j then 1 else
    Real.sin (angle M i - angle M j)^2 /
      (Real.sin (angle M i - angle M j)^2 - Real.sin (phase M)^2)

theorem weight_symm (M : ℕ) (i j : Fin M) : weight M i j = weight M j i := by
  by_cases h : i = j
  · subst j; rfl
  · simp only [weight, if_neg h, if_neg (Ne.symm h)]
    rw [show angle M j - angle M i = -(angle M i - angle M j) by ring, Real.sin_neg, neg_sq]

private theorem product_sine (d a : ℝ) :
    Real.sin (d+a) * Real.sin (d-a) = Real.sin d ^ 2 - Real.sin a ^ 2 := by
  rw [Real.sin_add, Real.sin_sub]
  nlinarith only
    [congrArg (fun x : ℝ => Real.sin d ^ 2 * x) (Real.sin_sq_add_cos_sq a),
     congrArg (fun x : ℝ => Real.sin a ^ 2 * x) (Real.sin_sq_add_cos_sq d)]

private theorem gap {M : ℕ} {i j : Fin M} (h : i < j) :
    0 < angle M j - angle M i - phase M ∧ angle M j - angle M i + phase M < Real.pi := by
  let k := Real.pi / (M : ℝ)
  have hm : (0 : ℝ) < M := by exact_mod_cast i.pos
  have hk : 0 < k := div_pos Real.pi_pos hm
  have hkm : k * M = Real.pi := div_mul_cancel₀ _ hm.ne'
  have hij : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from h)
  have hM : (j.val : ℝ) + 1 ≤ M := by exact_mod_cast j.isLt
  have hi : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
  change 0 < k * j.val - k * i.val - k/2 ∧ k * j.val - k * i.val + k/2 < Real.pi
  constructor
  · rw [show k * j.val - k * i.val - k/2 = k * ((j.val : ℝ)-i.val-1/2) by ring]
    exact mul_pos hk (by linarith)
  · rw [← hkm]
    rw [show k * j.val - k * i.val + k/2 = k * ((j.val : ℝ)-i.val+1/2) by ring]
    exact mul_lt_mul_of_pos_left (by linarith) hk

theorem weight_gt_one {M : ℕ} (i j : Fin M) (h : i ≠ j) : 1 < weight M i j := by
  suffices ordered : ∀ {i j : Fin M}, i < j → 1 < weight M j i by
    rcases lt_or_gt_of_ne h with hi | hj
    · rw [weight_symm]; exact ordered hi
    · exact ordered hj
  intro i j hij
  let d := angle M j - angle M i
  let a := phase M
  have ha : 0 < a := by
    dsimp [a, phase]
    have hm : (0 : ℝ) < M := by exact_mod_cast i.pos
    positivity
  have hap : a < Real.pi := by
    have hg := gap hij
    change 0 < d - a ∧ d+a < Real.pi at hg
    linarith [hg.1, hg.2]
  have hs₀ : Real.sin a ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ha hap).ne'
  obtain ⟨hl, hu⟩ := gap hij
  change 0 < d-a at hl
  change d+a < Real.pi at hu
  have hd : 0 < Real.sin d ^ 2 - Real.sin a ^ 2 := by
    rw [← product_sine]
    exact mul_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) hu)
      (Real.sin_pos_of_pos_of_lt_pi hl (by linarith))
  simp only [weight, if_neg hij.ne.symm]
  change 1 < Real.sin d ^ 2 / (Real.sin d ^ 2 - Real.sin a ^ 2)
  rw [lt_div_iff₀ hd, one_mul]
  linarith [sq_pos_of_ne_zero hs₀]

theorem weight_pos (M : ℕ) (i j : Fin M) : 0 < weight M i j := by
  by_cases h : i = j
  · simp [weight, h]
  · exact zero_lt_one.trans (weight_gt_one i j h)

theorem weight_factor {M : ℕ} (i j : Fin M) (hij : i ≠ j) :
    (Real.sin (angle M i - angle M j) / Real.sin (phase M + (angle M i - angle M j))) *
      (Real.sin (angle M j - angle M i) / Real.sin (phase M + (angle M j - angle M i))) = weight M i j := by
  let d := angle M i - angle M j
  let a := phase M
  have hs : angle M j - angle M i = -d := by dsimp [d]; ring
  simp only [weight, if_neg hij]
  change Real.sin d / Real.sin (a+d) * (Real.sin (angle M j-angle M i) /
    Real.sin (a+(angle M j-angle M i))) = Real.sin d ^ 2 / (Real.sin d ^ 2 - Real.sin a ^ 2)
  rw [hs, show a + -d = -(d-a) by ring, Real.sin_neg, Real.sin_neg, neg_div_neg_eq,
    div_mul_div_comm, add_comm a d, product_sine, pow_two]

private theorem weight_diff {M : ℕ} [NeZero M] (i j : Fin M) :
    weight M i j = weight M (i-j) 0 := by
  by_cases hij : i = j
  · subst j; simp [weight]
  have hz : i-j ≠ (0 : Fin M) := sub_ne_zero.mpr hij
  simp only [weight, if_neg hij, if_neg hz]
  suffices Real.sin (angle M i - angle M j)^2 =
      (Real.sin (angle M (i-j) - angle M 0))^2 by rw [this]
  have hval : ((i-j).val : ℝ) = (i.val : ℝ) - j.val + (if i < j then (M : ℝ) else 0) := by
    have eq := congrArg (fun z : ℤ => (z : ℝ)) (Fin.intCast_val_sub_eq_sub_add_ite i j)
    simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast] at eq
    by_cases h : i < j
    · have h' : ¬ j ≤ i := not_le.mpr h
      simpa only [h, h', if_true, if_false] using eq
    · have h' : j ≤ i := le_of_not_gt h
      simpa only [h, h', if_true, if_false, Nat.cast_zero] using eq
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast i.pos.ne'
  by_cases h : i < j
  · simp only [h, if_true] at hval
    rw [show angle M (i-j) - angle M 0 = angle M i - angle M j + Real.pi by
      simp only [angle, Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero, hval, mul_add, mul_sub,
        div_mul_cancel₀ _ hm]]
    simp only [Real.sin_add_pi, neg_sq]
  · simp only [h, if_false, add_zero] at hval
    rw [show angle M (i-j) - angle M 0 = angle M i - angle M j by
      simp only [angle, Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero, hval, mul_sub]]

theorem row_log_constant {M : ℕ} [NeZero M] (i : Fin M) :
    (∑ j : Fin M, Real.log (weight M i j)) = ∑ j : Fin M, Real.log (weight M j 0) := by
  let shift : Equiv.Perm (Fin M) :=
    ⟨fun j => i-j, fun j => i-j, fun j => sub_sub_cancel i j, fun j => sub_sub_cancel i j⟩
  calc
    _ = ∑ j : Fin M, Real.log (weight M (shift j) 0) :=
      Finset.sum_congr rfl fun j _ => congrArg Real.log (weight_diff i j)
    _ = _ := Equiv.sum_comp shift (fun j => Real.log (weight M j 0))

end

end CircleWeights460013

namespace IsingEnergy460013

open scoped BigOperators

noncomputable section

variable {α : Type*} [Fintype α] [LinearOrder α]

def edges (α : Type*) [Fintype α] [LinearOrder α] : Finset (α × α) :=
  Finset.univ.filter fun p => p.1 < p.2

theorem twice_sum_edges (f : α → α → ℝ) (hs : ∀ i j, f i j = f j i)
    (hd : ∀ i, f i i = 0) :
    (∑ i, ∑ j, f i j) = 2 * ∑ e ∈ edges α, f e.1 e.2 := by
  let forward : α × α → ℝ := fun e => if e.1 < e.2 then f e.1 e.2 else 0
  let backward : α × α → ℝ := fun e => if e.2 < e.1 then f e.1 e.2 else 0
  have hr : ∑ e, backward e = ∑ e, forward e := by
    calc
      _ = ∑ e, forward ((Equiv.prodComm α α) e) := by
        apply Finset.sum_congr rfl
        intro e _
        simp only [forward, backward, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, hs e.1 e.2]
      _ = _ := Equiv.sum_comp (Equiv.prodComm α α) forward
  have hf : ∑ e, forward e = ∑ e ∈ edges α, f e.1 e.2 := by
    simp only [edges, Finset.sum_filter, forward]
  rw [← Fintype.sum_prod_type (fun e : α × α => f e.1 e.2)]
  calc
    _ = ∑ e, (forward e + backward e) := by
      apply Finset.sum_congr rfl
      intro e _
      rcases lt_trichotomy e.1 e.2 with h | h | h
      · simp [forward, backward, h, h.not_gt]
      · simp [forward, backward, h, hd]
      · simp [forward, backward, h, h.not_gt]
    _ = _ := by rw [Finset.sum_add_distrib, hr, hf, two_mul]

def sign (x : Bool) : ℝ := if x then 1 else -1

def member (s : α → Bool) (i : α) : ℝ := if s i then 1 else 0

omit [Fintype α] [LinearOrder α] in
private theorem member_eq (s : α → Bool) (i : α) : member s i = (1 + sign (s i))/2 := by
  unfold member sign
  cases s i <;> norm_num

theorem energy (L : α → α → ℝ) (hdiag : ∀ i, L i i = 0)
    (hs : ∀ i j, L i j = L j i) (R c : ℝ) (hR : ∀ i, ∑ j, L i j = R) (s : α → Bool) :
    c*(∑ i, member s i) + (∑ i, ∑ j, member s i * member s j * L i j)/2 =
    ((Fintype.card α : ℝ) * (c/2 + R/8)) + (c/2 + R/4)*(∑ i, sign (s i)) +
      ∑ e ∈ edges α, (L e.1 e.2/4) * sign (s e.1) * sign (s e.2) := by
  let σ : α → ℝ := fun i => sign (s i)
  have hx : ∑ i, member s i = ((Fintype.card α : ℝ) + ∑ i, σ i)/2 := by
    simp only [member_eq, σ, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
  have hr : ∑ i, ∑ j, σ i * L i j = R*(∑ i, σ i) := by
    calc
      _ = ∑ i, σ i * R := Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, hR]
      _ = _ := by rw [← Finset.sum_mul, mul_comm]
  have hc : ∑ i, ∑ j, σ j * L i j = R*(∑ i, σ i) := by
    rw [Finset.sum_comm, ← hr]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs i j]
  have hbase : ∑ i, ∑ j, L i j = (Fintype.card α : ℝ) * R := by
    simp only [hR, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  let f : α → α → ℝ := fun i j => (L i j/4)*σ i*σ j
  have hpair := twice_sum_edges f (fun i j => by dsimp [f]; rw [hs i j]; ring)
    (fun i => by simp [f, hdiag])
  have expand : ∑ i, ∑ j, member s i * member s j * L i j =
      ((Fintype.card α : ℝ) * R + R*(∑ i, σ i) + R*(∑ i, σ i))/4 + (∑ i, ∑ j, f i j) := by
    calc
      _ = ∑ i, ∑ j, ((L i j + σ i * L i j + σ j * L i j)/4 + f i j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp only [member_eq, f, σ]; ring
      _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.sum_div, hbase, hr, hc]
  rw [hx, expand, hpair]
  change _ = _ + ∑ e ∈ edges α, f e.1 e.2
  ring

end

end IsingEnergy460013

open scoped BigOperators

namespace IsingFourier

def spin (b : Bool) : ℝ := if b then 1 else -1

def orderedEdges (α : Type*) [Fintype α] [LinearOrder α] : Finset (α × α) :=
  Finset.univ.filter fun p => p.1 < p.2

private def mix {α : Type*} (s t : α → Bool) : α → Bool := fun i => s i == t i

private lemma spin_mix {α : Type*} (s t : α → Bool) (i : α) :
    spin (mix s t i) = spin (s i) * spin (t i) := by
  cases hs : s i <;> cases ht : t i <;> simp [mix, spin, hs, ht]

private def mixEquiv {α : Type*} (s : α → Bool) : (α → Bool) ≃ (α → Bool) where
  toFun := mix s
  invFun := mix s
  left_inv t := by funext i; cases hs : s i <;> cases ht : t i <;> simp [mix, hs, ht]
  right_inv t := by funext i; cases hs : s i <;> cases ht : t i <;> simp [mix, hs, ht]

private lemma sum_character_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    (f : (α → Bool) → ℝ) (hf : ∀ s t, f (mix s t) = f s * f t) :
    0 ≤ ∑ s : α → Bool, f s := by
  by_cases hall : ∀ s, f s = 1
  · simp [hall]
  · push Not at hall
    obtain ⟨s, hs⟩ := hall
    have h := Fintype.sum_equiv (mixEquiv s) (fun t => f (mix s t)) f (by intro; rfl)
    simp only [hf s, ← Finset.mul_sum] at h
    have hzero : (f s - 1) * (∑ t : α → Bool, f t) = 0 := by
      rw [sub_mul, h, one_mul, sub_self]
    rw [(mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hs)]

/-- Every even spin product has a strictly positive unnormalized expectation under the
ferromagnetic factor product. The interactions are positive and the site factors may vary. -/
theorem sum_spin_products_pos {α : Type*} [Fintype α] [LinearOrder α]
    (D : Finset α) (hD : Even D.card) (t : α → α → ℝ) (u : α → ℝ)
    (ht : ∀ i j, i < j → 0 < t i j) (hu : ∀ i, 0 ≤ u i) :
    0 < ∑ s : α → Bool, (∏ i ∈ D, spin (s i)) *
      (∏ e ∈ orderedEdges α, (1 + t e.1 e.2 * spin (s e.1) * spin (s e.2))) *
      (∏ i : α, (1+u i * spin (s i))) := by
  let B := (Finset.univ : Finset α).disjSum (orderedEdges α)
  let weight : α ⊕ (α × α) → ℝ := Sum.elim u (fun e => t e.1 e.2)
  let sign (s : α → Bool) : α ⊕ (α × α) → ℝ :=
    Sum.elim (fun i => spin (s i)) (fun e => spin (s e.1) * spin (s e.2))
  let moment (F : Finset (α ⊕ (α × α))) (s : α → Bool) : ℝ :=
    (∏ i ∈ D, spin (s i)) * ∏ j ∈ F, sign s j
  have hweight (j : α ⊕ (α × α)) (hj : j ∈ B) : 0 ≤ weight j := by
    cases j with
    | inl i => exact hu i
    | inr e =>
      have he : e ∈ orderedEdges α := Finset.inr_mem_disjSum.mp hj
      exact (ht _ _ (Finset.mem_filter.mp he).2).le
  have hmoment (F : Finset (α ⊕ (α × α))) : 0 ≤ ∑ s : α → Bool, moment F s := by
    apply sum_character_nonneg
    intro s s'
    have hsign (j : α ⊕ (α × α)) : sign (mix s s') j = sign s j * sign s' j := by
      cases j with
      | inl i => exact spin_mix s s' i
      | inr e => simp only [sign, Sum.elim_inr, spin_mix]; ring
    simp only [moment, spin_mix, hsign, Finset.prod_mul_distrib]
    ring
  have hexpand : (∑ s : α → Bool, (∏ i ∈ D, spin (s i)) *
      (∏ e ∈ orderedEdges α, (1 + t e.1 e.2 * spin (s e.1) * spin (s e.2))) *
      (∏ i : α, (1+u i * spin (s i)))) =
      ∑ F ∈ B.powerset, (∏ j ∈ F, weight j) * ∑ s : α → Bool, moment F s := by
    calc
      _ = ∑ s : α → Bool, (∏ i ∈ D, spin (s i)) * ∏ j ∈ B, (1 + weight j * sign s j) := by
        apply Finset.sum_congr rfl
        intro s _
        dsimp only [B]
        rw [Finset.prod_disjSum]
        simp only [weight, sign, Sum.elim_inl, Sum.elim_inr, mul_assoc]
        ac_rfl
      _ = _ := by
        simp_rw [Finset.prod_one_add, Finset.mul_sum, Finset.prod_mul_distrib]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro F _
        apply Finset.sum_congr rfl
        intro s _
        unfold moment
        ring
  rw [hexpand]
  have hterm (F : Finset (α ⊕ (α × α))) (hF : F ∈ B.powerset) :
      0 ≤ (∏ j ∈ F, weight j) * ∑ s : α → Bool, moment F s :=
    mul_nonneg (Finset.prod_nonneg fun j hj => hweight j (Finset.mem_powerset.mp hF hj)) (hmoment F)
  have key : ∃ F ∈ B.powerset, 0 < (∏ j ∈ F, weight j) ∧ ∀ s, moment F s = 1 := by
    by_cases h : D.Nonempty
    · let a := D.min' h
      have ha : a ∈ D := D.min'_mem h
      let emb : α ↪ α ⊕ (α × α) :=
        ⟨fun i => Sum.inr (a, i), fun _ _ he => (Prod.mk.inj (Sum.inr.inj he)).2⟩
      have hlt (i : α) (hi : i ∈ D.erase a) : a < i :=
        lt_of_le_of_ne (D.min'_le i (Finset.mem_of_mem_erase hi))
          (Finset.ne_of_mem_erase hi).symm
      refine ⟨(D.erase a).map emb, Finset.mem_powerset.mpr ?_, ?_, ?_⟩
      · intro j hj
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
        change Sum.inr (a, i) ∈ B
        exact Finset.inr_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt i hi⟩)
      · rw [Finset.prod_map]
        exact Finset.prod_pos fun i hi => ht a i (hlt i hi)
      · intro s
        dsimp only [moment, sign]
        rw [Finset.prod_map]
        change (∏ i ∈ D, spin (s i)) * (∏ i ∈ D.erase a, (spin (s a) * spin (s i))) = 1
        rw [Finset.prod_mul_distrib, Finset.prod_const, ← Finset.mul_prod_erase D _ ha]
        have he : (D.erase a).card + 1 = D.card := Finset.card_erase_add_one ha
        calc
          _ = spin (s a) ^ ((D.erase a).card + 1) * ∏ i ∈ D.erase a, spin (s i)^2 := by
            rw [pow_succ, Finset.prod_pow]
            ring
          _ = 1 := by
            have hs (b : Bool) : spin b ^ 2 = 1 := by cases b <;> simp [spin]
            simp_rw [hs, Finset.prod_const_one, mul_one, he]
            rcases hD with ⟨k, hk⟩
            rw [hk, ← two_mul, pow_mul, hs, one_pow]
    · have hEmpty : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      exact ⟨∅, by simp, by simp, by simp [moment, hEmpty]⟩
  obtain ⟨F, hF, hpos, hm⟩ := key
  apply lt_of_lt_of_le (b := (∏ j ∈ F, weight j) * ∑ s : α → Bool, moment F s)
  · rw [show (∑ s : α → Bool, moment F s) = (Fintype.card (α → Bool) : ℝ) by simp [hm]]
    exact mul_pos hpos (Nat.cast_pos.mpr Fintype.card_pos)
  · exact Finset.single_le_sum hterm hF

/-- A uniform field of either sign is allowed for even spin moments. -/
theorem sum_spin_products_pos_uniform {α : Type*} [Fintype α] [LinearOrder α]
    (D : Finset α) (hD : Even D.card) (t : α → α → ℝ) (v : ℝ)
    (ht : ∀ i j, i < j → 0 < t i j) :
    0 < ∑ s : α → Bool, (∏ i ∈ D, spin (s i)) *
      (∏ e ∈ orderedEdges α, (1 + t e.1 e.2 * spin (s e.1) * spin (s e.2))) *
      (∏ i : α, (1 + v * spin (s i))) := by
  by_cases hv : 0 ≤ v
  · exact sum_spin_products_pos D hD t (fun _ => v) ht (fun _ => hv)
  have hpos := sum_spin_products_pos D hD t (fun _ => -v) ht
    (fun _ => neg_nonneg.mpr (le_of_not_ge hv))
  refine hpos.trans_eq ?_
  apply Fintype.sum_equiv (mixEquiv (fun _ => false))
  intro s
  have hflip (i : α) : spin (mix (fun _ => false) s i) = -spin (s i) := by
    rw [spin_mix, show spin false = -1 from rfl, neg_one_mul]
  simp only [mixEquiv, Equiv.coe_fn_mk, hflip, Finset.prod_neg,
    hD.neg_one_pow, one_mul, mul_neg, neg_mul, neg_neg]

end IsingFourier

open scoped BigOperators

namespace GasMoments460013

open OMA.S_mo_460013 CircleWeights460013

private theorem base_pos {M : ℕ} (hm : 0 < M) :
    0 < (1 / (M : ℝ)) / Real.sin (phase M) := by
  have hr : 0 < (M : ℝ) := by exact_mod_cast hm
  have h₁ : 1 ≤ (M : ℝ) := by exact_mod_cast hm
  have hπ : Real.pi / (M : ℝ) ≤ Real.pi := (div_le_iff₀ hr).mpr
    (by nlinarith only [Real.pi_pos, h₁])
  have hs : 0 < Real.sin (phase M) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · unfold phase; positivity
    · unfold phase; linarith [Real.pi_pos]
  exact div_pos (one_div_pos.mpr hr) hs

private theorem logMinor {M : ℕ} (hm : 0 < M) (n : ℕ) (x : Fin n → Fin M)
    (hx : Function.Injective x) :
    minorProduct (1 / (M : ℝ)) (phase M) n (fun i => OMA.S_mo_460013.angle M (x i)) =
      Real.exp ((n : ℝ) * Real.log ((1 / (M : ℝ)) / Real.sin (phase M)) +
        (∑ i, ∑ j, Real.log (weight M (x i) (x j))) / 2) := by
  let base : ℝ := (1 / (M : ℝ)) / Real.sin (phase M)
  induction n with
  | zero => simp [minorProduct]
  | succ n ih =>
    let tail : Fin n → Fin M := fun i => x i.succ
    let logWeight : Fin (n + 1) → Fin (n + 1) → ℝ := fun i j => Real.log (weight M (x i) (x j))
    have htail : Function.Injective tail := fun _ _ he => Fin.succ_injective _ (hx he)
    have hpair (i : Fin n) :
        rowFactor (phase M) (OMA.S_mo_460013.angle M (x i.succ)) (OMA.S_mo_460013.angle M (x 0)) *
        rowFactor (phase M) (OMA.S_mo_460013.angle M (x 0)) (OMA.S_mo_460013.angle M (x i.succ)) =
        weight M (x i.succ) (x 0) := by
      simpa only [rowFactor, OMA.S_mo_460013.angle, CircleWeights460013.angle, ← add_sub_assoc] using
        weight_factor (x i.succ) (x 0) (fun h => Fin.succ_ne_zero i (hx h))
    have h0 : ∑ j, logWeight 0 j = ∑ j : Fin n, logWeight j.succ 0 := by
      rw [Fin.sum_univ_succ, show logWeight 0 0 = 0 by simp [logWeight, weight], zero_add]
      exact Finset.sum_congr rfl fun j _ => congrArg Real.log (weight_symm M (x 0) (x j.succ))
    have hsum : ∑ i, ∑ j, logWeight i j =
        2 * (∑ i : Fin n, logWeight i.succ 0) + ∑ i : Fin n, ∑ j : Fin n, logWeight i.succ j.succ := by
      rw [Fin.sum_univ_succ, h0]
      simp_rw [Fin.sum_univ_succ (fun j => logWeight (Fin.succ _) j), Finset.sum_add_distrib]
      ring
    have hp : (∏ i : Fin n, weight M (x i.succ) (x 0)) =
        Real.exp (∑ i : Fin n, logWeight i.succ 0) := by
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun i _ => (Real.exp_log (weight_pos M _ _)).symm
    calc
      _ = (base * ∏ i : Fin n, weight M (x i.succ) (x 0)) *
          minorProduct (1 / (M : ℝ)) (phase M) n (fun i => OMA.S_mo_460013.angle M (tail i)) := by
        rw [minorProduct]
        simp only [← mul_assoc]
        rw [mul_assoc base, ← Finset.prod_mul_distrib]
        congr 2
        exact Finset.prod_congr rfl fun i _ => hpair i
      _ = Real.exp (Real.log base) * Real.exp (∑ i : Fin n, logWeight i.succ 0) *
          Real.exp ((n : ℝ) * Real.log base + (∑ i : Fin n, ∑ j : Fin n, logWeight i.succ j.succ) / 2) := by
        rw [hp, Real.exp_log (base_pos hm), ih tail htail]
      _ = _ := by
        rw [← Real.exp_add, ← Real.exp_add]
        change Real.exp _ = Real.exp (((n + 1 : ℕ) : ℝ) * Real.log base + (∑ i, ∑ j, logWeight i j) / 2)
        congr 1
        rw [hsum, Nat.cast_add, Nat.cast_one]
        ring

theorem moments_eq_exp {M : ℕ} (hm : 0 < M) (s : Finset (Fin M)) :
    moments M s = Real.exp ((s.card : ℝ) * Real.log ((1 / (M : ℝ)) / Real.sin (phase M)) +
      (∑ i ∈ s, ∑ j ∈ s, Real.log (weight M i j)) / 2) := by
  let e : Fin s.card ≃ s := (s.orderIsoOfFin rfl).toEquiv
  let x : Fin s.card → Fin M := fun i => (e i).val
  have h (f : Fin M → ℝ) : ∑ i, f (x i) = ∑ i ∈ s, f i := by
    calc
      _ = ∑ i : s, f i := Equiv.sum_comp e (fun i : s => f i)
      _ = _ := Finset.sum_coe_sort s f
  change minorProduct (1 / (M : ℝ)) (phase M) s.card (fun i => OMA.S_mo_460013.angle M (x i)) = _
  rw [logMinor hm s.card x (Subtype.val_injective.comp e.injective)]
  have hsum : (∑ i, ∑ j, Real.log (weight M (x i) (x j))) =
      ∑ i ∈ s, ∑ j ∈ s, Real.log (weight M i j) := by
    calc
      _ = ∑ i, ∑ j ∈ s, Real.log (weight M (x i) j) :=
        Finset.sum_congr rfl fun i _ => h (fun j => Real.log (weight M (x i) j))
      _ = _ := h (fun i => ∑ j ∈ s, Real.log (weight M i j))
  rw [hsum]

end GasMoments460013

namespace GasPositive460013

open scoped BigOperators

noncomputable section

private def prefactor (x : ℝ) : ℝ := (Real.exp x + Real.exp (-x))/2

private def response (x : ℝ) : ℝ :=
  (Real.exp x - Real.exp (-x))/(Real.exp x + Real.exp (-x))

private theorem prefactor_pos (x : ℝ) : 0 < prefactor x := by
  unfold prefactor
  positivity

private theorem response_pos {x : ℝ} (h : 0 < x) : 0 < response x := by
  unfold response
  apply div_pos _ (by positivity)
  exact sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))

private theorem exp_signed (x : ℝ) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    Real.exp (x * s) = prefactor x * (1 + response x * s) := by
  have hden : 0 < Real.exp x + Real.exp (-x) := by positivity
  rcases hs with rfl | rfl <;> unfold prefactor response <;>
    simp only [mul_one, mul_neg] <;> field_simp [hden.ne'] <;> ring

private theorem spin_cases (b : Bool) :
    IsingFourier.spin b = 1 ∨ IsingFourier.spin b = -1 := by
  cases b <;> norm_num [IsingFourier.spin]

private theorem spins_cases (b c : Bool) :
    IsingFourier.spin b * IsingFourier.spin c = 1 ∨
      IsingFourier.spin b * IsingFourier.spin c = -1 := by
  cases b <;> cases c <;> norm_num [IsingFourier.spin]

private def spinSet (α : Type*) [Fintype α] [DecidableEq α] : (α → Bool) ≃ Finset α :=
  { toFun := fun s => Finset.univ.filter fun i => s i
    invFun := fun S i => decide (i ∈ S)
    left_inv := fun s => funext fun i => by cases h : s i <;> simp [h]
    right_inv := fun S => Finset.ext fun i => by simp }

private def negativeSites {M : ℕ} (b : Fin M → Bool) : Finset (Fin M) :=
  Finset.univ.filter fun i => b i = false

private theorem even_negativeSites {M : ℕ} (b : Fin M → Bool)
    (hb : OMA.S_mo_460013.evenSpin b) : Even (negativeSites b).card := by
  apply (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℝ) ≠ 1)).mp
  have prod : (∏ i ∈ negativeSites b, (-1 : ℝ)) = ∏ i : Fin M, OMA.S_mo_460013.spin (b i) := by
    unfold negativeSites
    rw [Finset.prod_filter]
    exact Finset.prod_congr rfl fun i _ => by cases b i <;> simp [OMA.S_mo_460013.spin]
  rw [Finset.prod_const] at prod
  exact prod.trans hb

private theorem walsh {M : ℕ} (b s : Fin M → Bool) :
    (∏ i : Fin M, if i ∈ spinSet (Fin M) s then 1 else OMA.S_mo_460013.spin (b i)) =
      ∏ i ∈ negativeSites b, IsingFourier.spin (s i) := by
  simp only [negativeSites, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i _
  cases b i <;> cases hs : s i <;>
    simp [spinSet, hs, OMA.S_mo_460013.spin, IsingFourier.spin]

private theorem occupation_sum {M : ℕ} (s : Fin M → Bool) :
    ((spinSet (Fin M) s).card : ℝ) = ∑ i, IsingEnergy460013.member s i := by
  simp only [spinSet, IsingEnergy460013.member, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, mul_one]
  rfl

private theorem occupation_double {M : ℕ} (L : Fin M → Fin M → ℝ) (s : Fin M → Bool) :
    (∑ i ∈ spinSet (Fin M) s, ∑ j ∈ spinSet (Fin M) s, L i j) =
    ∑ i, ∑ j, IsingEnergy460013.member s i * IsingEnergy460013.member s j * L i j := by
  change (∑ i ∈ Finset.univ.filter (fun i => (s i : Prop)),
    ∑ j ∈ Finset.univ.filter (fun j => (s j : Prop)), L i j) = _
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : s i
  · simp [IsingEnergy460013.member, h]
  · simp only [h, if_true, IsingEnergy460013.member, one_mul, Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ => by cases s j <;> simp

private theorem translate_energy {M : ℕ} {L : Fin M → Fin M → ℝ} {c : ℝ}
    (hdiag : ∀ i, L i i = 0) (hs : ∀ i j, L i j = L j i) (R : ℝ)
    (hR : ∀ i, ∑ j, L i j = R) (s : Fin M → Bool) :
    c*((spinSet (Fin M) s).card : ℝ) + (∑ i ∈ spinSet (Fin M) s,
        ∑ j ∈ spinSet (Fin M) s, L i j)/2 =
      (M:ℝ)*(c/2+R/8) + (c/2+R/4)*(∑ i, IsingFourier.spin (s i)) +
      ∑ e ∈ IsingFourier.orderedEdges (Fin M),
        (L e.1 e.2/4) * IsingFourier.spin (s e.1) * IsingFourier.spin (s e.2) := by
  rw [occupation_sum, occupation_double]
  simpa only [Fintype.card_fin, IsingEnergy460013.sign, IsingEnergy460013.edges,
    IsingFourier.spin, IsingFourier.orderedEdges] using IsingEnergy460013.energy L hdiag hs R c hR s

private theorem factor_energy {M : ℕ} (b s : Fin M → Bool) (C H : ℝ)
    (J : Fin M → Fin M → ℝ) :
    (∏ i ∈ negativeSites b, IsingFourier.spin (s i)) * Real.exp
      (C + H*(∑ i, IsingFourier.spin (s i)) + ∑ e ∈ IsingFourier.orderedEdges (Fin M),
        J e.1 e.2 * IsingFourier.spin (s e.1) * IsingFourier.spin (s e.2)) =
    (Real.exp C * (∏ e ∈ IsingFourier.orderedEdges (Fin M), prefactor (J e.1 e.2)) *
      (∏ _ : Fin M, prefactor H)) *
    ((∏ i ∈ negativeSites b, IsingFourier.spin (s i)) *
      (∏ e ∈ IsingFourier.orderedEdges (Fin M),
        (1+response (J e.1 e.2)*IsingFourier.spin (s e.1)*IsingFourier.spin (s e.2))) *
      (∏ i : Fin M, (1+response H*IsingFourier.spin (s i)))) := by
  have horiz : Real.exp (H * (∑ i, IsingFourier.spin (s i))) =
      (∏ _ : Fin M, prefactor H) * ∏ i : Fin M, (1 + response H*IsingFourier.spin (s i)) := by
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => exp_signed H _ (spin_cases (s i))
  have pair : Real.exp (∑ e ∈ IsingFourier.orderedEdges (Fin M),
       J e.1 e.2 * IsingFourier.spin (s e.1) * IsingFourier.spin (s e.2)) =
      (∏ e ∈ IsingFourier.orderedEdges (Fin M), prefactor (J e.1 e.2)) *
      ∏ e ∈ IsingFourier.orderedEdges (Fin M),
        (1+response (J e.1 e.2)*IsingFourier.spin (s e.1)*IsingFourier.spin (s e.2)) := by
    rw [Real.exp_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun e _ => by
      simpa only [mul_assoc] using exp_signed (J e.1 e.2) _ (spins_cases (s e.1) (s e.2))
  rw [Real.exp_add, Real.exp_add, horiz, pair]
  ring

theorem positive_of_moments {M : ℕ} [NeZero M] (b : Fin M → Bool) (hb : OMA.S_mo_460013.evenSpin b)
    (c : ℝ) (hMom : ∀ S : Finset (Fin M), OMA.S_mo_460013.moments M S =
      Real.exp (c*(S.card:ℝ) + (∑ i ∈ S, ∑ j ∈ S, Real.log (CircleWeights460013.weight M i j))/2)) :
    0 < OMA.S_mo_460013.gas b := by
  let L : Fin M → Fin M → ℝ := fun i j => Real.log (CircleWeights460013.weight M i j)
  let R := ∑ j, L j 0
  let C := (M:ℝ)*(c/2+R/8)
  let H := c/2+R/4
  let J := fun i j => L i j/4
  let P := Real.exp C * (∏ e ∈ IsingFourier.orderedEdges (Fin M), prefactor (J e.1 e.2)) *
    (∏ _ : Fin M, prefactor H)
  have hdiag (i : Fin M) : L i i = 0 := by simp [L, CircleWeights460013.weight]
  have hsym (i j : Fin M) : L i j = L j i := congrArg Real.log (CircleWeights460013.weight_symm M i j)
  have hrow (i : Fin M) : (∑ j, L i j) = R := CircleWeights460013.row_log_constant i
  have hJ (i j : Fin M) (h : i < j) : 0 < response (J i j) := by
    apply response_pos
    change 0 < Real.log (CircleWeights460013.weight M i j)/4
    exact div_pos (Real.log_pos (CircleWeights460013.weight_gt_one i j h.ne)) (by norm_num)
  have hP : 0 < P := by
    exact mul_pos (mul_pos (Real.exp_pos _) (Finset.prod_pos fun _ _ => prefactor_pos _))
      (Finset.prod_pos fun _ _ => prefactor_pos _)
  have hPos := IsingFourier.sum_spin_products_pos_uniform (negativeSites b)
    (even_negativeSites b hb) (fun i j => response (J i j)) (response H) hJ
  unfold OMA.S_mo_460013.gas
  rw [← Equiv.sum_comp (spinSet (Fin M))]
  refine (mul_pos hP hPos).trans_eq ?_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  symm
  rw [walsh, hMom, translate_energy hdiag hsym R hrow]
  exact factor_energy b s C H J

end

end GasPositive460013

/-! Each sine Cauchy minor is a lattice-gas weight. Positive pair couplings
and translation invariance turn its Walsh transform into the even-spin
correlations of a ferromagnetic Ising model with uniform field. The latter
are strictly positive by the expansion over graphs, including the empty graph
for the constant coefficient. This proves positivity independently of the
existence or computational complexity of the limiting free energy. -/

theorem OMA.solution : OMA.R_mo_460013_R1.H1 := by
  intro m b hb
  let M := OMA.S_mo_460013.side m
  have hm : 0 < M := by dsimp [M, OMA.S_mo_460013.side]; omega
  apply @GasPositive460013.positive_of_moments M ⟨hm.ne'⟩ b hb
    (Real.log ((1 / (M : ℝ)) / Real.sin (CircleWeights460013.phase M)))
  intro S
  simpa only [mul_comm] using GasMoments460013.moments_eq_exp hm S
