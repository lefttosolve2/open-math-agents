import OMAStatements.S_mo_122200

-- Problem: Pointwise orthogonal parametrizations of a sphere (MathOverflow 122200)
-- Upstream: statements/mo-122200.lean (declaration OMA.S_mo_122200.main)
-- Credit: @vidyakin

open scoped InnerProductSpace Cardinal Topology
open Filter Set OMA.S_mo_122200

namespace OMA.Mo122200

private noncomputable def cantorTerm (s : ℕ → Bool) (k : ℕ) : ℝ :=
  if s k then (2 : ℝ) / 3 ^ (k + 1) else 0

private lemma summable_cantorBound : Summable (fun k : ℕ => (2 : ℝ) / 3 ^ (k + 1)) := by
  have h : (fun k : ℕ => (2 : ℝ) / 3 ^ (k + 1)) = fun k => (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ k := by
    ext k; rw [pow_succ, one_div, inv_pow]; ring
  rw [h]
  exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _

private lemma summable_cantorTerm (s : ℕ → Bool) : Summable (cantorTerm s) := by
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) summable_cantorBound
  · dsimp [cantorTerm]; split_ifs <;> positivity
  · dsimp [cantorTerm]; split_ifs
    · exact le_rfl
    · positivity

private noncomputable def cantorEmbed (s : ℕ → Bool) : ℝ :=
  ∑' k : ℕ, cantorTerm s k

private lemma continuous_cantorEmbed : Continuous cantorEmbed := by
  refine continuous_tsum (fun k => ?_) summable_cantorBound (fun k s => ?_)
  · exact (continuous_of_discreteTopology (f := fun b : Bool => if b then (2 : ℝ) / 3 ^ (k + 1) else 0)).comp
      (continuous_apply k)
  · dsimp [cantorTerm]; split_ifs
    · exact le_of_eq (abs_of_nonneg (by positivity))
    · rw [abs_zero]; positivity

private lemma tsum_cantor_tail (k : ℕ) :
    ∑' j : ℕ, (2 : ℝ) / 3 ^ (j + (k + 1) + 1) = (1 : ℝ) / 3 ^ (k + 1) := by
  have h : (fun j : ℕ => (2 : ℝ) / 3 ^ (j + (k + 1) + 1)) =
      fun j => ((2 : ℝ) / 3 ^ (k + 2)) * (1 / 3 : ℝ) ^ j := by
    ext j
    have hpow : (3 : ℝ) ^ (j + (k + 1) + 1) = (3 : ℝ) ^ (k + 2) * (3 : ℝ) ^ j := by
      rw [← pow_add]; congr 1; omega
    rw [hpow, one_div, inv_pow]; ring
  rw [h, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
  have hpow : (3 : ℝ) ^ (k + 2) = (3 : ℝ) ^ (k + 1) * 3 := by rw [pow_succ]
  rw [hpow]; field_simp; ring

private lemma cantorEmbed_lt_of_first_diff {s t : ℕ → Bool} {k : ℕ}
    (heq : ∀ m < k, s m = t m) (hs : s k = false) (ht : t k = true) :
    cantorEmbed s < cantorEmbed t := by
  unfold cantorEmbed
  rw [← (summable_cantorTerm s).sum_add_tsum_nat_add (k + 1),
      ← (summable_cantorTerm t).sum_add_tsum_nat_add (k + 1),
      Finset.sum_range_succ, Finset.sum_range_succ]
  have hpref : ∑ m ∈ Finset.range k, cantorTerm s m = ∑ m ∈ Finset.range k, cantorTerm t m :=
    Finset.sum_congr rfl fun m hm => by simp [cantorTerm, heq m (Finset.mem_range.mp hm)]
  have hsk : cantorTerm s k = 0 := by simp [cantorTerm, hs]
  have htk : cantorTerm t k = (2 : ℝ) / 3 ^ (k + 1) := by simp [cantorTerm, ht]
  have htail_s : ∑' j : ℕ, cantorTerm s (j + (k + 1)) ≤ (1 : ℝ) / 3 ^ (k + 1) := by
    rw [← tsum_cantor_tail k]
    refine Summable.tsum_le_tsum (fun j => ?_)
      ((summable_cantorTerm s).comp_injective (add_left_injective (k + 1)))
      (summable_cantorBound.comp_injective (add_left_injective (k + 1)))
    dsimp [cantorTerm]; split_ifs
    · exact le_rfl
    · positivity
  have htail_t : 0 ≤ ∑' j : ℕ, cantorTerm t (j + (k + 1)) :=
    tsum_nonneg fun j => by dsimp [cantorTerm]; split_ifs <;> positivity
  have hpos : (0 : ℝ) < (1 : ℝ) / 3 ^ (k + 1) := by positivity
  have htwo : (2 : ℝ) / 3 ^ (k + 1) = 2 * ((1 : ℝ) / 3 ^ (k + 1)) := by ring
  linarith

private lemma cantorEmbed_injective : Function.Injective cantorEmbed := by
  intro s t hst
  by_contra hne
  have hex : ∃ m, s m ≠ t m := Function.ne_iff.mp hne
  classical
  let k := Nat.find hex
  have hk : s k ≠ t k := Nat.find_spec hex
  have hmin : ∀ m < k, s m = t m := fun m hm => by_contra fun h => Nat.find_min hex hm h
  cases hsk : s k <;> cases htk : t k
  · exact hk (hsk.trans htk.symm)
  · exact (cantorEmbed_lt_of_first_diff hmin hsk htk).ne hst
  · exact (cantorEmbed_lt_of_first_diff (fun m hm => (hmin m hm).symm) htk hsk).ne hst.symm
  · exact hk (hsk.trans htk.symm)

private noncomputable def binTerm (s : ℕ → Bool) (k : ℕ) : ℝ :=
  if s k then (1 / 2 : ℝ) ^ (k + 1) else 0

private lemma summable_binBound : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) := by
  have h : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) = fun k => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
    ext k; rw [pow_succ']
  rw [h]
  exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _

private lemma summable_binTerm (s : ℕ → Bool) : Summable (binTerm s) := by
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) summable_binBound
  · dsimp [binTerm]; split_ifs <;> positivity
  · dsimp [binTerm]; split_ifs
    · exact le_rfl
    · positivity

private noncomputable def binVal (s : ℕ → Bool) : ℝ :=
  ∑' k : ℕ, binTerm s k

private lemma continuous_binVal : Continuous binVal := by
  refine continuous_tsum (fun k => ?_) summable_binBound (fun k s => ?_)
  · exact (continuous_of_discreteTopology (f := fun b : Bool => if b then (1 / 2 : ℝ) ^ (k + 1) else 0)).comp
      (continuous_apply k)
  · dsimp [binTerm]; split_ifs
    · exact le_of_eq (abs_of_nonneg (by positivity))
    · rw [abs_zero]; positivity

private noncomputable def binRem (x : ℝ) : ℕ → ℝ
  | 0 => x
  | k + 1 => if (1 / 2 : ℝ) ≤ binRem x k then 2 * binRem x k - 1 else 2 * binRem x k

private noncomputable def binDigit (x : ℝ) (k : ℕ) : Bool :=
  @decide ((1 / 2 : ℝ) ≤ binRem x k) (Classical.propDecidable _)

private lemma binRem_spec {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ k : ℕ, 0 ≤ binRem x k ∧ binRem x k ≤ 1 ∧
      x = (∑ i ∈ Finset.range k, binTerm (binDigit x) i) + (1 / 2 : ℝ) ^ k * binRem x k := by
  intro k
  induction k with
  | zero => simp [binRem, hx0, hx1]
  | succ k ih =>
    obtain ⟨h0, h1, hsum⟩ := ih
    by_cases h : (1 / 2 : ℝ) ≤ binRem x k
    · have hr : binRem x (k + 1) = 2 * binRem x k - 1 := by simp only [binRem, if_pos h]
      have ht : binTerm (binDigit x) k = (1 / 2 : ℝ) ^ (k + 1) := by
        simp only [binTerm, binDigit, decide_eq_true_eq, if_pos h]
      refine ⟨by linarith, by linarith, ?_⟩
      rw [Finset.sum_range_succ, ht, hr, pow_succ]
      linarith
    · have hr : binRem x (k + 1) = 2 * binRem x k := by simp only [binRem, if_neg h]
      have ht : binTerm (binDigit x) k = 0 := by
        simp only [binTerm, binDigit, decide_eq_true_eq, if_neg h]
      refine ⟨by linarith, by linarith, ?_⟩
      rw [Finset.sum_range_succ, ht, hr, pow_succ]
      linarith

private lemma binVal_binDigit {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    binVal (binDigit x) = x := by
  have h1 : Tendsto (fun k => ∑ i ∈ Finset.range k, binTerm (binDigit x) i) atTop
      (𝓝 (binVal (binDigit x))) :=
    (summable_binTerm (binDigit x)).hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun k => ∑ i ∈ Finset.range k, binTerm (binDigit x) i) atTop (𝓝 x) := by
    have hrem : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k * binRem x k) atTop (𝓝 0) := by
      refine squeeze_zero (fun k => ?_) (fun k => ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by positivity) (by norm_num))
      · exact mul_nonneg (by positivity) (binRem_spec hx0 hx1 k).1
      · calc (1 / 2 : ℝ) ^ k * binRem x k ≤ (1 / 2 : ℝ) ^ k * 1 :=
              mul_le_mul_of_nonneg_left (binRem_spec hx0 hx1 k).2.1 (by positivity)
          _ = (1 / 2 : ℝ) ^ k := mul_one _
    have hsub : (fun k => ∑ i ∈ Finset.range k, binTerm (binDigit x) i) =
        fun k => x - (1 / 2 : ℝ) ^ k * binRem x k := by
      ext k; linarith [(binRem_spec hx0 hx1 k).2.2]
    rw [hsub]
    simpa using tendsto_const_nhds.sub hrem
  exact tendsto_nhds_unique h1 h2

private noncomputable def decode1 (s : ℕ → Bool) : ℝ :=
  2 * binVal s - 1

private lemma continuous_decode1 : Continuous decode1 :=
  (continuous_const.mul continuous_binVal).sub continuous_const

private lemma decode1_surj {y : ℝ} (hy0 : -1 ≤ y) (hy1 : y ≤ 1) :
    ∃ s : ℕ → Bool, decode1 s = y := by
  refine ⟨binDigit ((y + 1) / 2), ?_⟩
  unfold decode1
  rw [binVal_binDigit (by linarith) (by linarith)]
  ring

private noncomputable def decodeMat (n : ℕ) (s : ℕ → Bool) : Fin n → Ambient n :=
  fun i => WithLp.toLp 2 (fun j => decode1 (fun k => s (i.val * n + j.val + n * n * k)))

private lemma continuous_decodeMat (n : ℕ) : Continuous (decodeMat n) := by
  rw [continuous_pi_iff]
  intro i
  refine (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp ?_
  rw [continuous_pi_iff]
  intro j
  refine continuous_decode1.comp ?_
  rw [continuous_pi_iff]
  intro k
  exact continuous_apply (i.val * n + j.val + n * n * k)

private lemma decodeMat_hits_unitSphere (n : ℕ) (hn : 0 < n) (Q : Fin n → UnitSphere n) :
    ∃ s : ℕ → Bool, decodeMat n s = fun i => (Q i : Ambient n) := by
  have hcoord : ∀ i j : Fin n, -1 ≤ (Q i : Ambient n) j ∧ (Q i : Ambient n) j ≤ 1 := by
    intro i j
    have hnorm : ‖(Q i : Ambient n)‖ = 1 := mem_sphere_zero_iff_norm.mp (Q i).2
    have hle : ‖(Q i : Ambient n) j‖ ≤ 1 := (PiLp.norm_apply_le (Q i : Ambient n) j).trans_eq hnorm
    exact abs_le.mp (by simpa [Real.norm_eq_abs] using hle)
  choose b hb using fun i j => decode1_surj (hcoord i j).1 (hcoord i j).2
  have hn2 : 0 < n * n := Nat.mul_pos hn hn
  let s : ℕ → Bool := fun m =>
    let r := m % (n * n)
    have hr : r < n * n := Nat.mod_lt m hn2
    have hi : r / n < n := (Nat.div_lt_iff_lt_mul hn).mpr hr
    have hj : r % n < n := Nat.mod_lt r hn
    b ⟨r / n, hi⟩ ⟨r % n, hj⟩ (m / (n * n))
  refine ⟨s, ?_⟩
  funext i
  ext j
  change decode1 (fun k => s (i.val * n + j.val + n * n * k)) = (Q i : Ambient n) j
  have hfun : (fun k => s (i.val * n + j.val + n * n * k)) = b i j := by
    funext k
    have hij : i.val * n + j.val < n * n := by
      calc i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left j.isLt _
        _ = (i.val + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n i.isLt
    have hmod : (i.val * n + j.val + n * n * k) % (n * n) = i.val * n + j.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hij]
    have hdiv : (i.val * n + j.val + n * n * k) / (n * n) = k := by
      rw [Nat.add_mul_div_left _ _ hn2, Nat.div_eq_of_lt hij, zero_add]
    have hq : (i.val * n + j.val) / n = i.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, add_zero]
    have hr' : (i.val * n + j.val) % n = j.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    dsimp only [s]
    simp only [hmod, hdiv, hq, hr', Fin.eta]
  rw [hfun, hb i j]

private noncomputable def embedC (n : ℕ) (s : ℕ → Bool) : Ambient (n - 1) :=
  WithLp.toLp 2 (fun idx : Fin (n - 1) => if idx.val = 0 then cantorEmbed s else 0)

private lemma exists_cantor_surjection (n : ℕ) (hn : 2 < n) :
    ∃ (C : Set (Ambient (n - 1))) (Ψ : C → (Fin n → Ambient n)),
      Continuous Ψ ∧ ∀ Q : Fin n → UnitSphere n, ∃ x : C, Ψ x = fun i => (Q i : Ambient n) := by
  have hcont : Continuous (embedC n) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin (n - 1) => ℝ)).comp ?_
    rw [continuous_pi_iff]
    intro idx
    by_cases h0 : idx.val = 0
    · simpa [h0] using continuous_cantorEmbed
    · simpa [h0] using continuous_const
  have hinj : Function.Injective (embedC n) := by
    intro s t hst
    have h0 : (embedC n s) ⟨0, by omega⟩ = (embedC n t) ⟨0, by omega⟩ :=
      congrArg (fun v : Ambient (n - 1) => v ⟨0, by omega⟩) hst
    exact cantorEmbed_injective (by simpa [embedC] using h0)
  let e : (ℕ → Bool) ≃ Set.range (embedC n) := Equiv.ofInjective (embedC n) hinj
  have he_cont : Continuous e := hcont.subtype_mk (fun s => ⟨s, rfl⟩)
  let he : (ℕ → Bool) ≃ₜ Set.range (embedC n) := he_cont.homeoOfEquivCompactToT2
  refine ⟨Set.range (embedC n), fun x => decodeMat n (he.symm x),
    (continuous_decodeMat n).comp he.symm.continuous, fun Q => ?_⟩
  obtain ⟨s, hs⟩ := decodeMat_hits_unitSphere n (by omega) Q
  exact ⟨he s, by simpa using hs⟩

private lemma rot2_avoiding {n : ℕ} {x y : Ambient n}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x, y⟫_ℝ = 0)
    (A B : Set (Ambient n)) (hA : #A < 𝔠) (hB : #B < 𝔠) :
    ∃ θ : ℝ,
      let u := Real.cos θ • x + Real.sin θ • y
      let w := (-Real.sin θ) • x + Real.cos θ • y
      ‖u‖ = 1 ∧ ‖w‖ = 1 ∧ ⟪u, w⟫_ℝ = 0 ∧ u ∉ A ∧ w ∉ B := by
  have hxx : ⟪x, x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
  have hyy : ⟪y, y⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hy]; norm_num
  have hyx : ⟪y, x⟫_ℝ = 0 := by rw [real_inner_comm, hxy]
  let c : ℝ → Ambient n := fun θ => Real.cos θ • x + Real.sin θ • y
  let s : ℝ → Ambient n := fun θ => (-Real.sin θ) • x + Real.cos θ • y
  have hcx : ∀ θ, ⟪c θ, x⟫_ℝ = Real.cos θ := fun θ => by
    simp [c, inner_add_left, inner_smul_left, hx, hyx]
  have hsy : ∀ θ, ⟪s θ, y⟫_ℝ = Real.cos θ := fun θ => by
    simp [s, inner_add_left, inner_smul_left, hy, hxy]
  let I : Set ℝ := Set.Ioo (0 : ℝ) (Real.pi / 2)
  have hI_sub : I ⊆ Set.Icc 0 Real.pi := fun θ hθ => ⟨hθ.1.le, by linarith [hθ.2, Real.pi_pos]⟩
  have hI_card : #I = 𝔠 := Cardinal.mk_Ioo_real (by positivity)
  have hc_inj : Set.InjOn c I := fun θ₁ h₁ θ₂ h₂ h =>
    Real.strictAntiOn_cos.injOn (hI_sub h₁) (hI_sub h₂) (by rw [← hcx θ₁, ← hcx θ₂, h])
  have hs_inj : Set.InjOn s I := fun θ₁ h₁ θ₂ h₂ h =>
    Real.strictAntiOn_cos.injOn (hI_sub h₁) (hI_sub h₂) (by rw [← hsy θ₁, ← hsy θ₂, h])
  have hbadA : #(↥(I ∩ c ⁻¹' A)) < 𝔠 := by
    calc #(↥(I ∩ c ⁻¹' A)) ≤ #A := Cardinal.mk_le_of_injective
          (f := fun z : ↥(I ∩ c ⁻¹' A) => (⟨c z.1, z.2.2⟩ : A))
          (fun z₁ z₂ h => Subtype.ext (hc_inj z₁.2.1 z₂.2.1 (congrArg Subtype.val h)))
      _ < 𝔠 := hA
  have hbadB : #(↥(I ∩ s ⁻¹' B)) < 𝔠 := by
    calc #(↥(I ∩ s ⁻¹' B)) ≤ #B := Cardinal.mk_le_of_injective
          (f := fun z : ↥(I ∩ s ⁻¹' B) => (⟨s z.1, z.2.2⟩ : B))
          (fun z₁ z₂ h => Subtype.ext (hs_inj z₁.2.1 z₂.2.1 (congrArg Subtype.val h)))
      _ < 𝔠 := hB
  have hbadU : #(↥((I ∩ c ⁻¹' A) ∪ (I ∩ s ⁻¹' B))) < 𝔠 :=
    (Cardinal.mk_union_le _ _).trans_lt
      (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hbadA hbadB)
  have hex : ∃ θ ∈ I, θ ∉ (I ∩ c ⁻¹' A) ∪ (I ∩ s ⁻¹' B) := by
    by_contra h
    push Not at h
    have hle : #I ≤ #(↥((I ∩ c ⁻¹' A) ∪ (I ∩ s ⁻¹' B))) := Cardinal.mk_le_mk_of_subset h
    rw [hI_card] at hle
    exact not_lt_of_ge hle hbadU
  obtain ⟨θ, hθI, hθnot⟩ := hex
  refine ⟨θ, ?_, ?_, ?_, fun h => hθnot (Or.inl ⟨hθI, h⟩), fun h => hθnot (Or.inr ⟨hθI, h⟩)⟩
  · have hsq : ‖c θ‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [c, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        hxx, hyy, hxy, hyx, RCLike.conj_to_real]
      have := Real.cos_sq_add_sin_sq θ
      linarith
    nlinarith [norm_nonneg (c θ)]
  · have hsq : ‖s θ‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [s, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        hxx, hyy, hxy, hyx, RCLike.conj_to_real]
      have := Real.cos_sq_add_sin_sq θ
      linarith
    nlinarith [norm_nonneg (s θ)]
  · simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      hxx, hyy, hxy, hyx, RCLike.conj_to_real]
    ring

private lemma rotate_avoiding {n : ℕ} :
    ∀ k : ℕ, ∀ (b : Fin (k + 2) → Ambient n), Orthonormal ℝ b →
      ∀ (T : Fin (k + 2) → Set (Ambient n)), (∀ i, #(T i) < 𝔠) →
      ∃ u : Fin (k + 2) → Ambient n,
        Orthonormal ℝ u ∧
        (∀ i, u i ∈ Submodule.span ℝ (Set.range b)) ∧
        (∀ i, u i ∉ T i)
  | 0, b, hb, T, hT => by
    obtain ⟨θ, hu, hw, huw, huA, hwB⟩ := rot2_avoiding (hb.1 0) (hb.1 1)
      (hb.2 (by decide : (0 : Fin 2) ≠ 1)) (T 0) (T 1) (hT 0) (hT 1)
    let u0 := Real.cos θ • b 0 + Real.sin θ • b 1
    let u1 := (-Real.sin θ) • b 0 + Real.cos θ • b 1
    let u : Fin 2 → Ambient n := ![u0, u1]
    have h0mem : b 0 ∈ Submodule.span ℝ (Set.range b) := Submodule.subset_span ⟨0, rfl⟩
    have h1mem : b 1 ∈ Submodule.span ℝ (Set.range b) := Submodule.subset_span ⟨1, rfl⟩
    refine ⟨u, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro i; fin_cases i <;> assumption
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact huw
      · rw [real_inner_comm]; exact huw
      · exact (hij rfl).elim
    · intro i; fin_cases i
      · exact Submodule.add_mem _ (Submodule.smul_mem _ _ h0mem) (Submodule.smul_mem _ _ h1mem)
      · exact Submodule.add_mem _ (Submodule.smul_mem _ _ h0mem) (Submodule.smul_mem _ _ h1mem)
    · intro i; fin_cases i <;> assumption
  | k + 1, b, hb, T, hT => by
    have h0last : (0 : Fin (k + 3)) ≠ Fin.last (k + 2) := by
      intro h; have := congrArg Fin.val h; simp at this
    obtain ⟨θ, hb0n, huln, hb0ul, -, hulT⟩ := rot2_avoiding (hb.1 0) (hb.1 (Fin.last (k + 2)))
      (hb.2 h0last) ∅ (T (Fin.last (k + 2)))
      (by simp [Cardinal.continuum_pos]) (hT (Fin.last (k + 2)))
    let b0' : Ambient n := Real.cos θ • b 0 + Real.sin θ • b (Fin.last (k + 2))
    let uLast : Ambient n := (-Real.sin θ) • b 0 + Real.cos θ • b (Fin.last (k + 2))
    let b' : Fin (k + 2) → Ambient n := fun i => if i = 0 then b0' else b i.castSucc
    have hb'_orth_ul : ∀ i : Fin (k + 2), ⟪b' i, uLast⟫_ℝ = 0 := by
      intro i
      dsimp only [b']
      split_ifs with hi
      · exact hb0ul
      · have hi0 : i.castSucc ≠ (0 : Fin (k + 3)) := fun h => hi (Fin.ext (by simpa using congrArg Fin.val h))
        have hil : i.castSucc ≠ Fin.last (k + 2) := Fin.castSucc_ne_last i
        simp only [uLast, inner_add_right, inner_smul_right, hb.2 hi0, hb.2 hil, mul_zero, add_zero]
    have hb'_on : Orthonormal ℝ b' := by
      refine ⟨fun i => ?_, fun i j hij => ?_⟩
      · dsimp only [b']; split_ifs with hi
        · exact hb0n
        · exact hb.1 i.castSucc
      · dsimp only [b']
        split_ifs with hi hj
        · exact (hij (hi.trans hj.symm)).elim
        · have hj0 : j.castSucc ≠ (0 : Fin (k + 3)) := fun h => hj (Fin.ext (by simpa using congrArg Fin.val h))
          have hjl : j.castSucc ≠ Fin.last (k + 2) := Fin.castSucc_ne_last j
          simp only [b0', inner_add_left, inner_smul_left, hb.2 hj0.symm, hb.2 hjl.symm,
            mul_zero, add_zero]
        · have hi0 : i.castSucc ≠ (0 : Fin (k + 3)) := fun h => hi (Fin.ext (by simpa using congrArg Fin.val h))
          have hil : i.castSucc ≠ Fin.last (k + 2) := Fin.castSucc_ne_last i
          simp only [b0', inner_add_right, inner_smul_right, hb.2 hi0, hb.2 hil,
            mul_zero, add_zero]
        · exact hb.2 (fun h => hij (Fin.castSucc_injective _ h))
    have hb'_span : ∀ i : Fin (k + 2), b' i ∈ Submodule.span ℝ (Set.range b) := by
      intro i; dsimp only [b']; split_ifs
      · exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.last (k + 2), rfl⟩))
      · exact Submodule.subset_span ⟨i.castSucc, rfl⟩
    obtain ⟨u', hu'_on, hu'_span, hu'_avoid⟩ :=
      rotate_avoiding k b' hb'_on (fun i => T i.castSucc) (fun i => hT i.castSucc)
    have hu'_orth_ul : ∀ i : Fin (k + 2), ⟪u' i, uLast⟫_ℝ = 0 := by
      intro i
      have hmem : u' i ∈ (Submodule.span ℝ {uLast})ᗮ := by
        have hsub : Submodule.span ℝ (Set.range b') ≤ (Submodule.span ℝ {uLast})ᗮ := by
          rw [Submodule.span_le]
          rintro _ ⟨j, rfl⟩
          change b' j ∈ (Submodule.span ℝ {uLast})ᗮ
          rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
          exact hb'_orth_ul j
        exact hsub (hu'_span i)
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp hmem
    let u : Fin (k + 3) → Ambient n := Fin.snoc u' uLast
    refine ⟨u, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [u, Fin.snoc_last]; exact huln
      · simpa [u] using hu'_on.1 j
    · intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · refine Fin.lastCases (fun h => (h rfl).elim) (fun j' _ => ?_) j
        dsimp only
        rw [real_inner_comm]
        simpa [u] using hu'_orth_ul j'
      · refine Fin.lastCases (fun _ => ?_) (fun j' h => ?_) j
        · simpa [u] using hu'_orth_ul i'
        · simpa [u] using hu'_on.2 (fun heq => h (congrArg Fin.castSucc heq))
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [u, Fin.snoc_last]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.last (k + 2), rfl⟩))
      · simp only [u, Fin.snoc_castSucc]
        have hle : Submodule.span ℝ (Set.range b') ≤ Submodule.span ℝ (Set.range b) := by
          rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩; exact hb'_span r
        exact hle (hu'_span j)
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [u, Fin.snoc_last]; exact hulT
      · simpa [u] using hu'_avoid j

private lemma exists_orthonormal_avoiding (n : ℕ) (hn : 2 < n) (i₀ : Fin n) (v : UnitSphere n)
    (S : Fin n → Set (UnitSphere n)) (hS : ∀ j, #(S j) < 𝔠) :
    ∃ Q : Fin n → UnitSphere n,
      Q i₀ = v ∧
      (∀ i j, i ≠ j → ⟪(Q i : Ambient n), (Q j : Ambient n)⟫_ℝ = 0) ∧
      (∀ j, j ≠ i₀ → Q j ∉ S j) := by
  classical
  let K : Submodule ℝ (Ambient n) := Submodule.span ℝ {(v : Ambient n)}
  have hv_norm : ‖(v : Ambient n)‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  have hv_ne : (v : Ambient n) ≠ 0 := by intro h; rw [h, norm_zero] at hv_norm; norm_num at hv_norm
  have hfinK : Module.finrank ℝ K = 1 := finrank_span_singleton hv_ne
  have hfinA : Module.finrank ℝ (Ambient n) = n := finrank_euclideanSpace_fin
  have hfin_add := Submodule.finrank_add_finrank_orthogonal K
  have hfin_orth : Module.finrank ℝ Kᗮ = n - 3 + 2 := by omega
  let ob := stdOrthonormalBasis ℝ Kᗮ
  let b : Fin (n - 3 + 2) → Ambient n := fun k => (ob (finCongr hfin_orth.symm k) : Ambient n)
  have hb_on : Orthonormal ℝ b := by
    refine ⟨fun k => ?_, fun k l hkl => ?_⟩
    · exact ob.orthonormal.1 (finCongr hfin_orth.symm k)
    · have hne : finCongr hfin_orth.symm k ≠ finCongr hfin_orth.symm l :=
        fun h => hkl ((finCongr hfin_orth.symm).injective h)
      exact ob.orthonormal.2 hne
  have hb_mem : ∀ k, b k ∈ Kᗮ := fun k => (ob (finCongr hfin_orth.symm k)).2
  have hcard : Fintype.card (Fin (n - 3 + 2)) = Fintype.card {j : Fin n // j ≠ i₀} := by
    rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
    omega
  let eIdx : Fin (n - 3 + 2) ≃ {j : Fin n // j ≠ i₀} := Fintype.equivOfCardEq hcard
  let T : Fin (n - 3 + 2) → Set (Ambient n) := fun k => Subtype.val '' (S (eIdx k).1)
  have hT : ∀ k, #(T k) < 𝔠 := fun k => (Cardinal.mk_image_le).trans_lt (hS (eIdx k).1)
  obtain ⟨u, hu_on, hu_span, hu_avoid⟩ := rotate_avoiding (n - 3) b hb_on T hT
  have hu_orth_v : ∀ k, ⟪(v : Ambient n), u k⟫_ℝ = 0 := by
    intro k
    have hle : Submodule.span ℝ (Set.range b) ≤ Kᗮ := by
      rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩; exact hb_mem r
    have hmem : u k ∈ Kᗮ := hle (hu_span k)
    exact (Submodule.mem_orthogonal K (u k)).mp hmem (v : Ambient n)
      (Submodule.subset_span (Set.mem_singleton _))
  let Q : Fin n → UnitSphere n := fun j =>
    if h : j = i₀ then v else ⟨u (eIdx.symm ⟨j, h⟩), mem_sphere_zero_iff_norm.mpr (hu_on.1 _)⟩
  refine ⟨Q, by simp [Q], ?_, ?_⟩
  · intro i j hij
    dsimp only [Q]
    by_cases hi : i = i₀ <;> by_cases hj : j = i₀
    · exact (hij (hi.trans hj.symm)).elim
    · simp only [dif_pos hi, dif_neg hj]; exact hu_orth_v _
    · simp only [dif_neg hi, dif_pos hj]; rw [real_inner_comm]; exact hu_orth_v _
    · simp only [dif_neg hi, dif_neg hj]
      exact hu_on.2 (fun h => hij (by
        have h1 : (⟨i, hi⟩ : {x : Fin n // x ≠ i₀}) = ⟨j, hj⟩ := eIdx.symm.injective h
        exact congrArg Subtype.val h1))
  · intro j hj hmem
    dsimp only [Q] at hmem
    rw [dif_neg hj] at hmem
    have hval : u (eIdx.symm ⟨j, hj⟩) ∈ T (eIdx.symm ⟨j, hj⟩) := by
      refine ⟨⟨u (eIdx.symm ⟨j, hj⟩), mem_sphere_zero_iff_norm.mpr (hu_on.1 _)⟩, ?_, rfl⟩
      simpa [eIdx.apply_symm_apply] using hmem
    exact hu_avoid _ hval

private lemma card_unitSphere_eq_continuum (n : ℕ) (hn : 2 < n) :
    #(UnitSphere n) = 𝔠 := by
  apply le_antisymm
  · calc #(UnitSphere n) ≤ #(Ambient n) := Cardinal.mk_subtype_le _
      _ = #(Fin n → ℝ) := Cardinal.mk_congr (WithLp.equiv 2 (Fin n → ℝ))
      _ = 𝔠 ^ (n : Cardinal) := by simp [Cardinal.mk_real]
      _ = 𝔠 := Cardinal.power_nat_eq Cardinal.aleph0_le_continuum (by omega)
  · let e0 : Ambient n := WithLp.toLp 2 (fun i : Fin n => if i.val = 0 then (1 : ℝ) else 0)
    let e1 : Ambient n := WithLp.toLp 2 (fun i : Fin n => if i.val = 1 then (1 : ℝ) else 0)
    have h0n : ‖e0‖ = 1 := by
      have hsq : ‖e0‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)]
        · simp [e0]
        · intro b _ hb
          have hne : b.val ≠ 0 := fun h => hb (Fin.ext h)
          simp [e0, hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      nlinarith [norm_nonneg e0]
    have h1n : ‖e1‖ = 1 := by
      have hsq : ‖e1‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin n)]
        · simp [e1]
        · intro b _ hb
          have hne : b.val ≠ 1 := fun h => hb (Fin.ext h)
          simp [e1, hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      nlinarith [norm_nonneg e1]
    have h01 : ⟪e0, e1⟫_ℝ = 0 := by
      rw [PiLp.inner_apply]
      apply Finset.sum_eq_zero
      intro b _
      dsimp only [e0, e1]
      split_ifs <;> simp_all
    let f : ↥(Set.Ioo (0 : ℝ) (Real.pi / 2)) → UnitSphere n := fun θ =>
      ⟨Real.cos θ.1 • e0 + Real.sin θ.1 • e1, mem_sphere_zero_iff_norm.mpr (by
        have hxx : ⟪e0, e0⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, h0n]; norm_num
        have hyy : ⟪e1, e1⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, h1n]; norm_num
        have hyx : ⟪e1, e0⟫_ℝ = 0 := by rw [real_inner_comm, h01]
        have hsq : ‖Real.cos θ.1 • e0 + Real.sin θ.1 • e1‖ ^ 2 = 1 := by
          rw [← real_inner_self_eq_norm_sq]
          simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
            hxx, hyy, h01, hyx, RCLike.conj_to_real]
          have := Real.cos_sq_add_sin_sq θ.1
          linarith
        nlinarith [norm_nonneg (Real.cos θ.1 • e0 + Real.sin θ.1 • e1)])⟩
    have hf_inj : Function.Injective f := by
      intro θ₁ θ₂ h
      have h0 : (f θ₁ : Ambient n) ⟨0, by omega⟩ = (f θ₂ : Ambient n) ⟨0, by omega⟩ :=
        congrArg (fun z : UnitSphere n => (z : Ambient n) ⟨0, by omega⟩) h
      simp only [f, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e0, e1, ↓reduceIte,
        show (0 : ℕ) ≠ 1 by decide, mul_one, mul_zero, add_zero] at h0
      exact Subtype.ext (Real.strictAntiOn_cos.injOn
        ⟨θ₁.2.1.le, by linarith [θ₁.2.2, Real.pi_pos]⟩
        ⟨θ₂.2.1.le, by linarith [θ₂.2.2, Real.pi_pos]⟩ h0)
    rw [← Cardinal.mk_Ioo_real (show (0 : ℝ) < Real.pi / 2 by positivity)]
    exact Cardinal.mk_le_of_injective hf_inj

private lemma exists_orthonormal_bijective_family (n : ℕ) (hn : 2 < n) :
    ∃ Γ : Set (Fin n → UnitSphere n),
      (∀ Q ∈ Γ, ∀ i j : Fin n, i ≠ j → ⟪(Q i : Ambient n), (Q j : Ambient n)⟫_ℝ = 0) ∧
      (∀ i : Fin n, ∀ Q₁ ∈ Γ, ∀ Q₂ ∈ Γ, Q₁ i = Q₂ i → Q₁ = Q₂) ∧
      (∀ i : Fin n, ∀ v : UnitSphere n, ∃ Q ∈ Γ, Q i = v) := by
  classical
  let α := Cardinal.continuum.ord.ToType
  have hcard_eq : #α = #(UnitSphere n × Fin n) := by
    rw [Cardinal.mk_ord_toType, Cardinal.mk_prod, card_unitSphere_eq_continuum n hn,
      Cardinal.mk_fintype, Fintype.card_fin, Cardinal.lift_id, Cardinal.lift_id]
    have hpos : (n : Cardinal) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hlt : (n : Cardinal) ≤ 𝔠 := (Cardinal.natCast_lt_aleph0 (n := n)).le.trans Cardinal.aleph0_le_continuum
    exact (Cardinal.mul_eq_left Cardinal.aleph0_le_continuum hlt hpos).symm
  obtain ⟨e⟩ := Cardinal.eq.mp hcard_eq
  let S_of : (a : α) → ((b : α) → b < a → Option (Fin n → UnitSphere n)) →
      Fin n → Set (UnitSphere n) :=
    fun a rec j => {w : UnitSphere n | ∃ b, ∃ hba : b < a, ∃ Q, rec b hba = some Q ∧ Q j = w}
  have hS_of : ∀ (a : α) (rec : (b : α) → b < a → Option (Fin n → UnitSphere n)) (j : Fin n),
      #(S_of a rec j) < 𝔠 := by
    intro a rec j
    choose fb hfb_lt hfbQ hfb_eq hfb_val using fun w : S_of a rec j => w.2
    have hinj : Function.Injective (fun w : S_of a rec j => (⟨fb w, hfb_lt w⟩ : Set.Iio a)) := by
      intro w₁ w₂ h
      have hb : fb w₁ = fb w₂ := congrArg Subtype.val h
      have heq1 := hfb_eq w₁
      have heq2 := hfb_eq w₂
      have hQ : hfbQ w₁ = hfbQ w₂ := by
        have : rec (fb w₁) (hfb_lt w₁) = rec (fb w₂) (hfb_lt w₂) := by congr 1
        rw [heq1, heq2] at this
        exact Option.some.inj this
      exact Subtype.ext ((hfb_val w₁).symm.trans ((congrFun hQ j).trans (hfb_val w₂)))
    have hlt_a : #(Set.Iio a) < 𝔠 := by
      simpa [α, Cardinal.mk_ord_toType] using Cardinal.mk_Iio_lt a (by simp [α])
    exact (Cardinal.mk_le_of_injective hinj).trans_lt hlt_a
  let step : (a : α) → ((b : α) → b < a → Option (Fin n → UnitSphere n)) →
      Option (Fin n → UnitSphere n) := fun a rec =>
    if ∃ b, ∃ hba : b < a, ∃ Q, rec b hba = some Q ∧ Q (e a).2 = (e a).1 then
      none
    else
      some (exists_orthonormal_avoiding n hn (e a).2 (e a).1 (S_of a rec) (hS_of a rec)).choose
  let F : α → Option (Fin n → UnitSphere n) := WellFounded.fix wellFounded_lt step
  have hF_spec : ∀ a Q, F a = some Q →
      Q (e a).2 = (e a).1 ∧
      (∀ i j, i ≠ j → ⟪(Q i : Ambient n), (Q j : Ambient n)⟫_ℝ = 0) ∧
      (∀ j, ∀ b < a, ∀ Q', F b = some Q' → Q' j ≠ Q j) := by
    intro a Q hFa
    have hfix : F a = step a (fun b _ => F b) := WellFounded.fix_eq wellFounded_lt step a
    rw [hfix] at hFa
    dsimp only [step] at hFa
    by_cases hhit : ∃ b, ∃ _ : b < a, ∃ Q', F b = some Q' ∧ Q' (e a).2 = (e a).1
    · rw [if_pos hhit] at hFa
      simp at hFa
    · rw [if_neg hhit] at hFa
      have hQeq := Option.some.inj hFa
      subst hQeq
      have hspec := (exists_orthonormal_avoiding n hn (e a).2 (e a).1
        (S_of a (fun b _ => F b)) (hS_of a (fun b _ => F b))).choose_spec
      refine ⟨hspec.1, hspec.2.1, fun j b hba Q' hFb heq => ?_⟩
      by_cases hj : j = (e a).2
      · subst hj
        exact hhit ⟨b, hba, Q', hFb, heq.trans hspec.1⟩
      · exact hspec.2.2 j hj ⟨b, hba, Q', hFb, heq⟩
  let Γ : Set (Fin n → UnitSphere n) := {Q | ∃ a : α, F a = some Q}
  refine ⟨Γ, ?_, ?_, ?_⟩
  · rintro Q ⟨a, hFa⟩ i j hij
    exact (hF_spec a Q hFa).2.1 i j hij
  · rintro i Q₁ ⟨a₁, hF₁⟩ Q₂ ⟨a₂, hF₂⟩ heq
    rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
    · exact ((hF_spec a₂ Q₂ hF₂).2.2 i a₁ hlt Q₁ hF₁ heq).elim
    · exact Option.some.inj (hF₁.symm.trans hF₂)
    · exact ((hF_spec a₁ Q₁ hF₁).2.2 i a₂ hgt Q₂ hF₂ heq.symm).elim
  · intro i v
    let a := e.symm (v, i)
    have hea : e a = (v, i) := e.apply_symm_apply (v, i)
    have hfix : F a = step a (fun b _ => F b) := WellFounded.fix_eq wellFounded_lt step a
    by_cases hhit : ∃ b, ∃ _ : b < a, ∃ Q, F b = some Q ∧ Q (e a).2 = (e a).1
    · obtain ⟨b, _, Q, hFb, hQv⟩ := hhit
      rw [hea] at hQv
      exact ⟨Q, ⟨b, hFb⟩, hQv⟩
    · have hFa : ∃ Q, F a = some Q := by
        rw [hfix]; dsimp only [step]; rw [if_neg hhit]; exact ⟨_, rfl⟩
      obtain ⟨Q, hQ⟩ := hFa
      have hQv := (hF_spec a Q hQ).1
      rw [hea] at hQv
      exact ⟨Q, ⟨a, hQ⟩, hQv⟩

end OMA.Mo122200

theorem OMA.solution : type_of% @OMA.S_mo_122200.main := by
  intro n hn
  obtain ⟨C, Ψ, hΨ_cont, hΨ_surj⟩ := OMA.Mo122200.exists_cantor_surjection n hn
  obtain ⟨Γ, hΓ_orth, hΓ_inj, hΓ_surj⟩ := OMA.Mo122200.exists_orthonormal_bijective_family n hn
  choose xQ hxQ using fun Q : Γ => hΨ_surj Q.1
  let domain : Set (Ambient (n - 1)) := {p | ∃ Q : Γ, (xQ Q : Ambient (n - 1)) = p}
  have hdom_mem : ∀ p : domain, p.1 ∈ C := fun p => by
    rcases p.2 with ⟨Q, hQ⟩; rw [← hQ]; exact (xQ Q).2
  have hΨ_sphere : ∀ (i : Fin n) (p : domain),
      Ψ ⟨p.1, hdom_mem p⟩ i ∈ Metric.sphere (0 : Ambient n) 1 := by
    intro i p
    rcases p.2 with ⟨Q, hQ⟩
    have heq : (⟨p.1, hdom_mem p⟩ : C) = xQ Q := Subtype.ext hQ.symm
    rw [heq, hxQ Q]
    exact (Q.1 i).2
  let maps : Fin n → domain → UnitSphere n := fun i p =>
    ⟨Ψ ⟨p.1, hdom_mem p⟩ i, hΨ_sphere i p⟩
  refine ⟨domain, maps, fun i => ⟨?_, ?_, ?_⟩, ?_⟩
  · refine Continuous.subtype_mk ?_ _
    exact (continuous_apply i).comp (hΨ_cont.comp (continuous_subtype_val.subtype_mk hdom_mem))
  · intro p₁ p₂ h
    rcases p₁.2 with ⟨Q₁, hQ₁⟩
    rcases p₂.2 with ⟨Q₂, hQ₂⟩
    have h1 : maps i p₁ = Q₁.1 i := by
      apply Subtype.ext
      change Ψ ⟨p₁.1, hdom_mem p₁⟩ i = (Q₁.1 i : Ambient n)
      have heq : (⟨p₁.1, hdom_mem p₁⟩ : C) = xQ Q₁ := Subtype.ext hQ₁.symm
      rw [heq, hxQ Q₁]
    have h2 : maps i p₂ = Q₂.1 i := by
      apply Subtype.ext
      change Ψ ⟨p₂.1, hdom_mem p₂⟩ i = (Q₂.1 i : Ambient n)
      have heq : (⟨p₂.1, hdom_mem p₂⟩ : C) = xQ Q₂ := Subtype.ext hQ₂.symm
      rw [heq, hxQ Q₂]
    have hQeq : Q₁ = Q₂ := Subtype.ext (hΓ_inj i Q₁.1 Q₁.2 Q₂.1 Q₂.2 (h1.symm.trans (h.trans h2)))
    subst hQeq
    exact Subtype.ext (hQ₁.symm.trans hQ₂)
  · intro v
    obtain ⟨Q, hQΓ, hQv⟩ := hΓ_surj i v
    let p : domain := ⟨(xQ ⟨Q, hQΓ⟩ : Ambient (n - 1)), ⟨⟨Q, hQΓ⟩, rfl⟩⟩
    refine ⟨p, ?_⟩
    apply Subtype.ext
    change Ψ ⟨p.1, hdom_mem p⟩ i = (v : Ambient n)
    have heq : (⟨p.1, hdom_mem p⟩ : C) = xQ ⟨Q, hQΓ⟩ := Subtype.ext rfl
    rw [heq, hxQ ⟨Q, hQΓ⟩]
    exact congrArg Subtype.val hQv
  · intro p i j hij
    rcases p.2 with ⟨Q, hQ⟩
    have h1 : (maps i p : Ambient n) = (Q.1 i : Ambient n) := by
      change Ψ ⟨p.1, hdom_mem p⟩ i = (Q.1 i : Ambient n)
      have heq : (⟨p.1, hdom_mem p⟩ : C) = xQ Q := Subtype.ext hQ.symm
      rw [heq, hxQ Q]
    have h2 : (maps j p : Ambient n) = (Q.1 j : Ambient n) := by
      change Ψ ⟨p.1, hdom_mem p⟩ j = (Q.1 j : Ambient n)
      have heq : (⟨p.1, hdom_mem p⟩ : C) = xQ Q := Subtype.ext hQ.symm
      rw [heq, hxQ Q]
    rw [h1, h2]
    exact hΓ_orth Q.1 Q.2 i j hij
