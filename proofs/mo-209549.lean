import OMAStatements.S_mo_209549

/-!
# Disproof of MO 209549 for all `ℓ^p(ℕ, ℂ)` with `1 ≤ p < ∞`, `p ≠ 2`


For every `1 ≤ p < ∞` with `p ≠ 2`, we construct a strongly continuous linear isometric
representation of the compact abelian group `G = ∏_{k : ℕ} (ZMod 2)^k × (ZMod 2)^k` on
`ℓ^p(ℕ, ℂ)` by left translation on disjoint finite blocks `H_k` of size `2^{2k}`. For any
vector `v` sufficiently close to `δ_1` on block `k`, the orbit span `W = span(π(G)·v)`
contains all `2^{2k} - 1` nontrivial Walsh characters `χ_s` on block `k`, and every
irreducible decomposition of `W` must contain each line `ℂ · χ_s` uniquely. Comparing the
Dirichlet-type sum `w₁ = ∑_{s ≠ 1} χ_s` with the normalized bent-function sum
`w₂ = 2^{-k} ∑_{s ≠ 1} bent(s) χ_s` cancels the `ℓ^q`-norm identically for every `1 ≤ q ≤ ∞`
and forces `2^{k |1 - 2/p|} ≤ 4 K`, contradicting any uniform constant `K > 0`.
-/

namespace MO209549Proof

open scoped ENNReal
open OMA.S_mo_209549

/-! ### Part 1: The compact exponent-2 abelian group and Walsh characters -/

abbrev B (k : ℕ) : Type := Fin k → ZMod 2
abbrev H (k : ℕ) : Type := Multiplicative (B k × B k)

local instance instTopH (k : ℕ) : TopologicalSpace (H k) := ⊥

local instance instDiscreteH (k : ℕ) : DiscreteTopology (H k) := ⟨rfl⟩

local instance instCompactH (k : ℕ) : CompactSpace (H k) := Finite.compactSpace

local instance instTopGroupH (k : ℕ) : IsTopologicalGroup (H k) :=
  { continuous_mul := continuous_of_discreteTopology
    continuous_inv := continuous_of_discreteTopology }

abbrev G : Type := ∀ k : ℕ, H k

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

private lemma H_mul_self {k : ℕ} (x : H k) : x * x = 1 := by
  change Multiplicative.ofAdd (Multiplicative.toAdd x + Multiplicative.toAdd x) =
    Multiplicative.ofAdd 0
  congr 1
  ext i <;> exact zmod2_add_self _

private lemma H_inv_eq {k : ℕ} (x : H k) : x⁻¹ = x := by
  apply inv_eq_of_mul_eq_one_right
  exact H_mul_self x

private lemma G_mul_self (g : G) : g * g = 1 := by
  funext k
  exact H_mul_self (g k)

private lemma card_H (k : ℕ) : Fintype.card (H k) = 2 ^ (2 * k) := by
  rw [Fintype.card_congr (Multiplicative.toAdd : H k ≃ B k × B k)]
  simp [B, Fintype.card_prod, ZMod.card, two_mul, pow_add]

private def dot {k : ℕ} (u v : B k) : ZMod 2 :=
  ∑ j : Fin k, u j * v j

private lemma dot_comm {k : ℕ} (u v : B k) : dot u v = dot v u := by
  unfold dot
  congr 1; funext j; ring

private lemma dot_add_right {k : ℕ} (u v w : B k) : dot u (v + w) = dot u v + dot u w := by
  unfold dot
  simp [Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma dot_add_left {k : ℕ} (u v w : B k) : dot (u + v) w = dot u w + dot v w := by
  rw [dot_comm, dot_add_right, dot_comm w u, dot_comm w v]

private lemma dot_zero_right {k : ℕ} (u : B k) : dot u 0 = 0 := by
  simp [dot]

private lemma dot_zero_left {k : ℕ} (v : B k) : dot 0 v = 0 := by
  simp [dot]

private def sign (z : ZMod 2) : ℂ :=
  if z = 0 then 1 else -1

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

private lemma sign_zero : sign 0 = 1 := rfl

private lemma sign_one : sign 1 = -1 := by
  unfold sign
  rw [if_neg]
  decide

private lemma sign_add (a b : ZMod 2) : sign (a + b) = sign a * sign b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [sign_zero, sign_one, zmod2_add_self]

private lemma norm_sign (a : ZMod 2) : ‖sign a‖ = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> simp [sign_zero, sign_one]

private lemma sign_mul_self (a : ZMod 2) : sign a * sign a = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> simp [sign_zero, sign_one]

private lemma sign_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    sign (∑ i ∈ s, f i) = ∏ i ∈ s, sign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sign_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, sign_add, ih]

private lemma sum_sign_zmod2 (c : ZMod 2) :
    (∑ x : ZMod 2, sign (c * x)) = if c = 0 then (2 : ℂ) else 0 := by
  rw [Fintype.sum_eq_add (0 : ZMod 2) 1 (by decide)
    (fun x hx => by
      rcases zmod2_cases x with rfl | rfl
      · exact (hx.1 rfl).elim
      · exact (hx.2 rfl).elim)]
  rcases zmod2_cases c with rfl | rfl
  · simp [sign_zero]; norm_num
  · have h1 : (1 : ZMod 2) ≠ 0 := by decide
    simp [sign_zero, sign_one, h1]

private lemma sum_sign_dot {k : ℕ} (u : B k) :
    (∑ v : B k, sign (dot u v)) = if u = 0 then (2 : ℂ) ^ k else 0 := by
  have h1 : (∑ v : B k, sign (dot u v)) = ∏ j : Fin k, ∑ x : ZMod 2, sign (u j * x) := by
    rw [Fintype.prod_sum]
    congr 1; funext v
    exact sign_sum Finset.univ (fun j => u j * v j)
  rw [h1]
  by_cases hu : u = 0
  · subst hu
    simp [sign_zero]
  · simp only [hu, ↓reduceIte]
    have hex : ∃ j : Fin k, u j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hu (funext hall)
    rcases hex with ⟨j, hj⟩
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [sum_sign_zmod2, if_neg hj]

private def chi {k : ℕ} (s x : H k) : ℂ :=
  sign (dot (Multiplicative.toAdd s).1 (Multiplicative.toAdd x).1 +
    dot (Multiplicative.toAdd s).2 (Multiplicative.toAdd x).2)

private lemma chi_one {k : ℕ} (s : H k) : chi s 1 = 1 := by
  simp [chi, dot_zero_right, sign_zero]

private lemma chi_one_left {k : ℕ} (x : H k) : chi 1 x = 1 := by
  simp [chi, dot_zero_left, sign_zero]

private lemma chi_mul {k : ℕ} (s x y : H k) : chi s (x * y) = chi s x * chi s y := by
  unfold chi
  simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, dot_add_right]
  have : dot (Multiplicative.toAdd s).1 (Multiplicative.toAdd x).1 +
      dot (Multiplicative.toAdd s).1 (Multiplicative.toAdd y).1 +
      (dot (Multiplicative.toAdd s).2 (Multiplicative.toAdd x).2 +
      dot (Multiplicative.toAdd s).2 (Multiplicative.toAdd y).2) =
      (dot (Multiplicative.toAdd s).1 (Multiplicative.toAdd x).1 +
      dot (Multiplicative.toAdd s).2 (Multiplicative.toAdd x).2) +
      (dot (Multiplicative.toAdd s).1 (Multiplicative.toAdd y).1 +
      dot (Multiplicative.toAdd s).2 (Multiplicative.toAdd y).2) := by ring
  rw [this, sign_add]

private lemma chi_comm {k : ℕ} (s x : H k) : chi s x = chi x s := by
  unfold chi
  rw [dot_comm (Multiplicative.toAdd s).1, dot_comm (Multiplicative.toAdd s).2]

private lemma norm_chi {k : ℕ} (s x : H k) : ‖chi s x‖ = 1 :=
  norm_sign _

private lemma sum_chi {k : ℕ} (s : H k) :
    (∑ x : H k, chi s x) = if s = 1 then (2 : ℂ) ^ (2 * k) else 0 := by
  let sa := (Multiplicative.toAdd s).1
  let sb := (Multiplicative.toAdd s).2
  have hsum : (∑ x : H k, chi s x) =
      (∑ xa : B k, sign (dot sa xa)) * (∑ xb : B k, sign (dot sb xb)) := by
    trans (∑ p : B k × B k, sign (dot sa p.1) * sign (dot sb p.2))
    · refine Fintype.sum_equiv (Multiplicative.toAdd : H k ≃ B k × B k) _ _ ?_
      intro x
      unfold chi
      exact sign_add _ _
    · rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun xa _ => ?_
      rw [Finset.mul_sum]
  rw [hsum, sum_sign_dot sa, sum_sign_dot sb]
  by_cases hs : s = 1
  · subst hs
    have hsa : sa = 0 := rfl
    have hsb : sb = 0 := rfl
    simp [hsa, hsb, two_mul, pow_add]
  · simp only [hs, ↓reduceIte]
    have hne : sa ≠ 0 ∨ sb ≠ 0 := by
      by_contra h
      push Not at h
      apply hs
      apply Multiplicative.toAdd.injective
      exact Prod.ext h.1 h.2
    rcases hne with hsa | hsb
    · simp [hsa]
    · simp [hsb]

private def bent {k : ℕ} (x : H k) : ℂ :=
  sign (dot (Multiplicative.toAdd x).1 (Multiplicative.toAdd x).2)

private lemma norm_bent {k : ℕ} (x : H k) : ‖bent x‖ = 1 :=
  norm_sign _

private lemma bent_one {k : ℕ} : bent (1 : H k) = 1 := by
  simp [bent, dot_zero_left, sign_zero]

private lemma sum_bent_mul_chi {k : ℕ} (x : H k) :
    (∑ s : H k, bent s * chi s x) = (2 : ℂ) ^ k * bent x := by
  let xa := (Multiplicative.toAdd x).1
  let xb := (Multiplicative.toAdd x).2
  have h1 : (∑ s : H k, bent s * chi s x) =
      ∑ sa : B k, sign (dot sa xa) * ∑ sb : B k, sign (dot (sa + xb) sb) := by
    trans (∑ p : B k × B k, sign (dot p.1 xa) * sign (dot (p.1 + xb) p.2))
    · refine Fintype.sum_equiv (Multiplicative.toAdd : H k ≃ B k × B k) _ _ ?_
      intro s
      unfold bent chi
      rw [← sign_add, ← sign_add]
      congr 1
      rw [dot_add_left, dot_comm xb (Multiplicative.toAdd s).2]
      ring
    · rw [Fintype.sum_prod_type]
      congr 1; funext sa
      rw [Finset.mul_sum]
  rw [h1]
  have h2 : ∀ sa : B k, (∑ sb : B k, sign (dot (sa + xb) sb)) =
      if sa = xb then (2 : ℂ) ^ k else 0 := by
    intro sa
    rw [sum_sign_dot]
    have hiff : sa + xb = 0 ↔ sa = xb := by
      constructor
      · intro h
        have := congrArg (· + xb) h
        simpa [add_assoc, show xb + xb = 0 from funext fun j => zmod2_add_self _] using this
      · rintro rfl
        exact funext fun j => zmod2_add_self _
    simp [hiff]
  simp_rw [h2]
  simp [bent, xa, xb, dot_comm, mul_comm]

/-! ### Part 2: Index bijection and the isometric representation on `ℓ^p(ℕ, ℂ)` -/

private instance instInfiniteSigmaH : Infinite (Σ k : ℕ, H k) :=
  Infinite.of_injective (fun k : ℕ => (⟨k, 1⟩ : Σ k : ℕ, H k))
    (fun _ _ h => (Sigma.mk.inj_iff.1 h).1)

private noncomputable def eIdx : (Σ k : ℕ, H k) ≃ ℕ :=
  Nonempty.some <| Cardinal.eq.mp <| by
    rw [Cardinal.mk_eq_aleph0, Cardinal.mk_denumerable]

private def permSigma (g : G) : (Σ k : ℕ, H k) ≃ (Σ k : ℕ, H k) where
  toFun p := ⟨p.1, g p.1 * p.2⟩
  invFun p := ⟨p.1, g p.1 * p.2⟩
  left_inv p := by simp [← mul_assoc, H_mul_self]
  right_inv p := by simp [← mul_assoc, H_mul_self]

private noncomputable def perm (g : G) : ℕ ≃ ℕ :=
  eIdx.symm.trans ((permSigma g).trans eIdx)

private lemma perm_one (n : ℕ) : perm 1 n = n := by
  simp [perm, permSigma]

private lemma perm_mul (g h : G) (n : ℕ) : perm (g * h) n = perm g (perm h n) := by
  simp [perm, permSigma, mul_assoc]

private lemma perm_symm (g : G) : (perm g).symm = perm g := by
  ext n
  have h : perm g (perm g n) = n := by
    rw [← perm_mul, G_mul_self, perm_one]
  exact (perm g).injective (by simp [h])

private lemma perm_block (g : G) (n : ℕ) : (eIdx.symm (perm g n)).1 = (eIdx.symm n).1 := by
  simp [perm, permSigma]

private lemma perm_eIdx (g : G) (k : ℕ) (x : H k) :
    perm g (eIdx ⟨k, x⟩) = eIdx ⟨k, g k * x⟩ := by
  simp [perm, permSigma]

section FixedP

variable {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

private abbrev qP (p : ℝ) : ℝ≥0∞ := ENNReal.ofReal p
private abbrev LpC (p : ℝ) : Type := lp (fun _ : ℕ => ℂ) (qP p)

omit [Fact (1 ≤ ENNReal.ofReal p)] in
private lemma qP_toReal (hp : 1 ≤ p) : (qP p).toReal = p :=
  ENNReal.toReal_ofReal (by linarith)

omit [Fact (1 ≤ ENNReal.ofReal p)] in
private lemma qP_toReal_pos (hp : 1 ≤ p) : 0 < (qP p).toReal := by
  rw [qP_toReal hp]; linarith

omit [Fact (1 ≤ ENNReal.ofReal p)] in
private lemma qP_ne_zero (hp : 1 ≤ p) : qP p ≠ 0 := by
  intro h
  have := qP_toReal_pos hp
  simp [h] at this

private noncomputable def actFun (hp : 1 ≤ p) (g : G) (x : LpC p) : LpC p :=
  ⟨fun n => x (perm g n), by
    change Memℓp (fun n => x (perm g n)) (qP p)
    rw [memℓp_gen_iff (qP_toReal_pos hp)]
    have hx := (lp.memℓp x).summable (qP_toReal_pos hp)
    exact (Equiv.summable_iff (e := perm g)).2 hx⟩

omit [Fact (1 ≤ ENNReal.ofReal p)] in
private lemma actFun_apply (hp : 1 ≤ p) (g : G) (x : LpC p) (n : ℕ) :
    actFun hp g x n = x (perm g n) := rfl

omit [Fact (1 ≤ ENNReal.ofReal p)] in
private lemma norm_actFun (hp : 1 ≤ p) (g : G) (x : LpC p) : ‖actFun hp g x‖ = ‖x‖ := by
  rw [lp.norm_eq_tsum_rpow (qP_toReal_pos hp), lp.norm_eq_tsum_rpow (qP_toReal_pos hp)]
  congr 1
  exact Equiv.tsum_eq (perm g) (fun n => ‖x n‖ ^ (qP p).toReal)

private noncomputable def actLI (hp : 1 ≤ p) (g : G) : LpC p →ₗᵢ[ℂ] LpC p where
  toFun := actFun hp g
  map_add' x y := by ext n; simp [actFun_apply]
  map_smul' c x := by ext n; simp [actFun_apply]
  norm_map' := norm_actFun hp g

private noncomputable def truncToBlks (hp : 1 ≤ p) (S : Finset ℕ) (x : LpC p) : LpC p :=
  ⟨fun n => if (eIdx.symm n).1 ∈ S then x n else 0, by
    change Memℓp (fun n => if (eIdx.symm n).1 ∈ S then x n else 0) (qP p)
    rw [memℓp_gen_iff (qP_toReal_pos hp)]
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
      ((lp.memℓp x).summable (qP_toReal_pos hp))
    split_ifs
    · exact le_rfl
    · rw [norm_zero, Real.zero_rpow (ne_of_gt (qP_toReal_pos hp))]; positivity⟩

private lemma actLI_truncToBlks_eq (hp : 1 ≤ p) (S : Finset ℕ) (x : LpC p) {g g₀ : G}
    (hg : ∀ k ∈ S, g k = g₀ k) :
    actLI hp g (truncToBlks hp S x) = actLI hp g₀ (truncToBlks hp S x) := by
  ext n
  change (if (eIdx.symm (perm g n)).1 ∈ S then x (perm g n) else 0) =
    (if (eIdx.symm (perm g₀ n)).1 ∈ S then x (perm g₀ n) else 0)
  rw [perm_block g n, perm_block g₀ n]
  split_ifs with hmem
  · simp only [perm, Equiv.trans_apply, permSigma, Equiv.coe_fn_mk]
    rw [hg _ hmem]
  · rfl

private lemma continuous_orbit_actLI (hp : 1 ≤ p) (x : LpC p) :
    Continuous (fun g : G => actLI hp g x) := by
  rw [continuous_iff_continuousAt]
  intro g₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hp_pos : 0 < p := by linarith
  have htr : (qP p).toReal = p := qP_toReal hp
  have hsum : HasSum (fun n : ℕ => ‖x n‖ ^ p) (‖x‖ ^ p) := by
    have := lp.hasSum_norm (qP_toReal_pos hp) x
    rwa [htr] at this
  have hδ_pos : 0 < (ε / 2) ^ p := Real.rpow_pos_of_pos (by linarith) p
  have hmem : Set.Ioo (‖x‖ ^ p - (ε / 2) ^ p) (‖x‖ ^ p + (ε / 2) ^ p) ∈ nhds (‖x‖ ^ p) :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hev := (hsum.eventually hmem)
  rcases hev.exists with ⟨s, hs⟩
  have hsub : ‖x‖ ^ p - ∑ n ∈ s, ‖x n‖ ^ p < (ε / 2) ^ p := by
    linarith [hs.1]
  let S : Finset ℕ := s.image (fun n => (eIdx.symm n).1)
  let y : LpC p := truncToBlks hp S x
  have hnorm_sub : ‖x - y‖ < ε / 2 := by
    have htsum_eq : ‖x - y‖ ^ p = ∑' n : ℕ, ‖(x - y) n‖ ^ p := by
      have := lp.norm_rpow_eq_tsum (qP_toReal_pos hp) (x - y)
      rwa [htr] at this
    have hle_tail :
        ∑' n : ℕ, ‖(x - y) n‖ ^ p ≤ ∑' n : ℕ, (if n ∈ s then (0 : ℝ) else ‖x n‖ ^ p) := by
      have hsumm1 : Summable (fun n : ℕ => ‖(x - y) n‖ ^ p) := by
        have := (lp.memℓp (x - y)).summable (qP_toReal_pos hp)
        rwa [htr] at this
      have hsumm2 : Summable (fun n : ℕ => if n ∈ s then (0 : ℝ) else ‖x n‖ ^ p) := by
        refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
          (fun n => ?_) hsum.summable
        split_ifs
        · positivity
        · exact le_rfl
      refine Summable.tsum_le_tsum (fun n => ?_) hsumm1 hsumm2
      change ‖x n - (if (eIdx.symm n).1 ∈ S then x n else 0)‖ ^ p ≤
        if n ∈ s then 0 else ‖x n‖ ^ p
      by_cases hn : n ∈ s
      · have hS : (eIdx.symm n).1 ∈ S := Finset.mem_image_of_mem _ hn
        simp [hn, hS, Real.zero_rpow (ne_of_gt hp_pos)]
      · simp only [hn, ↓reduceIte]
        split_ifs
        · rw [sub_self, norm_zero, Real.zero_rpow (ne_of_gt hp_pos)]; positivity
        · simp
    have htail_val : (∑' n : ℕ, if n ∈ s then (0 : ℝ) else ‖x n‖ ^ p) =
        ‖x‖ ^ p - ∑ n ∈ s, ‖x n‖ ^ p := by
      have hsplit : (∑ n ∈ s, ‖x n‖ ^ p) + (∑' n : ℕ, if n ∈ s then (0 : ℝ) else ‖x n‖ ^ p) =
          ∑' n : ℕ, ‖x n‖ ^ p := by
        have hfin : (∑ n ∈ s, ‖x n‖ ^ p) = ∑' n : ℕ, (if n ∈ s then ‖x n‖ ^ p else 0) := by
          rw [tsum_eq_sum (s := s)]
          · exact Finset.sum_congr rfl fun n hn => by simp [hn]
          · intro n hn; simp [hn]
        rw [hfin, ← Summable.tsum_add]
        · congr 1; funext n; split_ifs <;> ring
        · exact summable_of_ne_finset_zero (s := s) fun n hn => by simp [hn]
        · refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
            (fun n => by split_ifs <;> [positivity; exact le_rfl]) hsum.summable
      linarith [hsum.tsum_eq]
    have hpow_lt : ‖x - y‖ ^ p < (ε / 2) ^ p := by
      rw [htsum_eq]
      exact lt_of_le_of_lt (hle_tail.trans_eq htail_val) hsub
    by_contra hge
    push Not at hge
    have : (ε / 2) ^ p ≤ ‖x - y‖ ^ p := Real.rpow_le_rpow (by linarith) hge (le_of_lt hp_pos)
    linarith
  let U : Set G := {g : G | ∀ k ∈ S, g k = g₀ k}
  have hU_open : IsOpen U := by
    have : U = ⋂ k ∈ S, {g : G | g k = g₀ k} := by ext g; simp [U]
    rw [this]
    refine S.finite_toSet.isOpen_biInter fun k _ => ?_
    exact isOpen_discrete ({g₀ k} : Set (H k)) |>.preimage (continuous_apply k)
  have hU_mem : U ∈ nhds g₀ := hU_open.mem_nhds (fun _ _ => rfl)
  filter_upwards [hU_mem] with g hg
  rw [dist_eq_norm]
  have hgy : actLI hp g y = actLI hp g₀ y := actLI_truncToBlks_eq hp S x hg
  have hdiff : actLI hp g x - actLI hp g₀ x =
      actLI hp g (x - y) - actLI hp g₀ (x - y) := by
    rw [map_sub, map_sub, hgy]
    abel
  rw [hdiff]
  calc ‖actLI hp g (x - y) - actLI hp g₀ (x - y)‖
      ≤ ‖actLI hp g (x - y)‖ + ‖actLI hp g₀ (x - y)‖ := norm_sub_le _ _
    _ = ‖x - y‖ + ‖x - y‖ := by rw [(actLI hp g).norm_map, (actLI hp g₀).norm_map]
    _ < ε / 2 + ε / 2 := add_lt_add hnorm_sub hnorm_sub
    _ = ε := by ring

private noncomputable def counterRep (hp : 1 ≤ p) : IsometricRep G (LpC p) where
  act := actLI hp
  map_one x := by ext n; simp [actLI, actFun_apply, perm_one]
  map_mul g h x := by
    ext n
    change x (perm (g * h) n) = x (perm h (perm g n))
    rw [mul_comm g h, perm_mul]
  continuous_orbit := continuous_orbit_actLI hp

/-! ### Part 3: Block embeddings, characters, and bent test vectors -/

private def embedBlkFn (k : ℕ) (f : H k → ℂ) : (Σ k' : ℕ, H k') → ℂ
  | ⟨k', x⟩ => if h : k' = k then f (h ▸ x) else 0

private noncomputable def embedBlk (hp : 1 ≤ p) (k : ℕ) (f : H k → ℂ) : LpC p :=
  ⟨fun n => embedBlkFn k f (eIdx.symm n), by
    change Memℓp (fun n => embedBlkFn k f (eIdx.symm n)) (qP p)
    rw [memℓp_gen_iff (qP_toReal_pos hp)]
    refine summable_of_ne_finset_zero (s := Finset.univ.image (fun x : H k => eIdx ⟨k, x⟩)) ?_
    intro n hn
    obtain ⟨⟨k', x'⟩, rfl⟩ := eIdx.surjective n
    have hne : k' ≠ k := by
      intro heq; subst heq
      exact hn (Finset.mem_image_of_mem _ (Finset.mem_univ x'))
    simp [embedBlkFn, hne, Real.zero_rpow (ne_of_gt (qP_toReal_pos hp))]⟩

omit [Fact (1 ≤ ENNReal.ofReal p)] in
private lemma embedBlk_apply_self (hp : 1 ≤ p) (k : ℕ) (f : H k → ℂ) (x : H k) :
    embedBlk hp k f (eIdx ⟨k, x⟩) = f x := by
  change embedBlkFn k f (eIdx.symm (eIdx ⟨k, x⟩)) = f x
  rw [eIdx.symm_apply_apply]
  simp [embedBlkFn]

omit [Fact (1 ≤ ENNReal.ofReal p)] in
private lemma embedBlk_apply_ne (hp : 1 ≤ p) {k k' : ℕ} (h : k' ≠ k) (f : H k → ℂ) (x : H k') :
    embedBlk hp k f (eIdx ⟨k', x⟩) = 0 := by
  change embedBlkFn k f (eIdx.symm (eIdx ⟨k', x⟩)) = 0
  rw [eIdx.symm_apply_apply]
  simp [embedBlkFn, h]

omit [Fact (1 ≤ ENNReal.ofReal p)] in
private lemma embedBlk_add (hp : 1 ≤ p) (k : ℕ) (f₁ f₂ : H k → ℂ) :
    embedBlk hp k (f₁ + f₂) = embedBlk hp k f₁ + embedBlk hp k f₂ := by
  ext n
  obtain ⟨⟨k', x⟩, rfl⟩ := eIdx.surjective n
  by_cases h : k' = k
  · subst h; simp [embedBlk_apply_self]
  · simp [embedBlk_apply_ne hp h]

omit [Fact (1 ≤ ENNReal.ofReal p)] in
private lemma embedBlk_sub (hp : 1 ≤ p) (k : ℕ) (f₁ f₂ : H k → ℂ) :
    embedBlk hp k (f₁ - f₂) = embedBlk hp k f₁ - embedBlk hp k f₂ := by
  ext n
  obtain ⟨⟨k', x⟩, rfl⟩ := eIdx.surjective n
  by_cases h : k' = k
  · subst h; simp [embedBlk_apply_self]
  · simp [embedBlk_apply_ne hp h]

omit [Fact (1 ≤ ENNReal.ofReal p)] in
private lemma embedBlk_smul (hp : 1 ≤ p) (k : ℕ) (c : ℂ) (f : H k → ℂ) :
    embedBlk hp k (c • f) = c • embedBlk hp k f := by
  ext n
  obtain ⟨⟨k', x⟩, rfl⟩ := eIdx.surjective n
  by_cases h : k' = k
  · subst h; simp [embedBlk_apply_self]
  · simp [embedBlk_apply_ne hp h]

omit [Fact (1 ≤ ENNReal.ofReal p)] in
private lemma embedBlk_sum (hp : 1 ≤ p) {ι : Type*} (s : Finset ι) (k : ℕ) (f : ι → H k → ℂ) :
    embedBlk hp k (∑ i ∈ s, f i) = ∑ i ∈ s, embedBlk hp k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext n
    obtain ⟨⟨k', x⟩, rfl⟩ := eIdx.surjective n
    by_cases h : k' = k
    · subst h; simp [embedBlk_apply_self]
    · simp [embedBlk_apply_ne hp h]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, embedBlk_add, ih]

omit [Fact (1 ≤ ENNReal.ofReal p)] in
private lemma norm_embedBlk (hp : 1 ≤ p) (k : ℕ) (f : H k → ℂ) :
    ‖embedBlk hp k f‖ = (∑ x : H k, ‖f x‖ ^ p) ^ (1 / p) := by
  rw [lp.norm_eq_tsum_rpow (qP_toReal_pos hp), qP_toReal hp]
  congr 1
  rw [tsum_eq_sum (s := Finset.univ.image (fun x : H k => eIdx ⟨k, x⟩))]
  · rw [Finset.sum_image]
    · exact Finset.sum_congr rfl fun x _ => by rw [embedBlk_apply_self]
    · intro x _ y _ hxy
      have := eIdx.injective hxy
      simpa using this
  · intro n hn
    obtain ⟨⟨k', x'⟩, rfl⟩ := eIdx.surjective n
    have hne : k' ≠ k := by
      intro heq; subst heq
      exact hn (Finset.mem_image_of_mem _ (Finset.mem_univ x'))
    rw [embedBlk_apply_ne hp hne]
    simp [Real.zero_rpow (by linarith : p ≠ 0)]

private lemma act_embedBlk (hp : 1 ≤ p) (g : G) (k : ℕ) (f : H k → ℂ) :
    (counterRep hp).act g (embedBlk hp k f) = embedBlk hp k (fun x => f (g k * x)) := by
  ext n
  obtain ⟨⟨k', x⟩, rfl⟩ := eIdx.surjective n
  change embedBlk hp k f (perm g (eIdx ⟨k', x⟩)) = _
  rw [perm_eIdx]
  by_cases h : k' = k
  · subst h; simp [embedBlk_apply_self]
  · simp [embedBlk_apply_ne hp h]

private noncomputable def deltaVec (hp : 1 ≤ p) (k : ℕ) : LpC p :=
  embedBlk hp k (fun x => if x = 1 then 1 else 0)

omit [Fact (1 ≤ ENNReal.ofReal p)] in
private lemma norm_deltaVec (hp : 1 ≤ p) (k : ℕ) : ‖deltaVec hp k‖ = 1 := by
  rw [deltaVec, norm_embedBlk]
  have hsum : (∑ x : H k, ‖(if x = 1 then (1 : ℂ) else 0)‖ ^ p) = 1 := by
    rw [Finset.sum_eq_single (1 : H k)]
    · simp
    · intro x _ hx; simp [hx, Real.zero_rpow (by linarith : p ≠ 0)]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, Real.one_rpow]

private noncomputable def chiVec (hp : 1 ≤ p) (k : ℕ) (s : H k) : LpC p :=
  embedBlk hp k (fun x => chi s x)

private lemma act_chiVec (hp : 1 ≤ p) (g : G) (k : ℕ) (s : H k) :
    (counterRep hp).act g (chiVec hp k s) = chi s (g k) • chiVec hp k s := by
  rw [chiVec, act_embedBlk, ← embedBlk_smul]
  congr 1; funext x
  exact chi_mul s (g k) x

omit [Fact (1 ≤ ENNReal.ofReal p)] in
private lemma norm_chiVec (hp : 1 ≤ p) (k : ℕ) (s : H k) :
    ‖chiVec hp k s‖ = ((2 : ℝ) ^ (2 * k)) ^ (1 / p) := by
  rw [chiVec, norm_embedBlk]
  simp only [norm_chi, Real.one_rpow, Finset.sum_const, Finset.card_univ, card_H,
    nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]

private lemma chiVec_ne_zero (hp : 1 ≤ p) (k : ℕ) (s : H k) : chiVec hp k s ≠ 0 := by
  intro h
  have hn := norm_chiVec hp k s
  rw [h, norm_zero] at hn
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ (2 * k)) ^ (1 / p) := by positivity
  linarith

private noncomputable def w1 (hp : 1 ≤ p) (k : ℕ) : LpC p :=
  ∑ s ∈ Finset.univ.filter (· ≠ (1 : H k)), chiVec hp k s

private noncomputable def w2 (hp : 1 ≤ p) (k : ℕ) : LpC p :=
  ((2 : ℂ) ^ k)⁻¹ • ∑ s ∈ Finset.univ.filter (· ≠ (1 : H k)), bent s • chiVec hp k s

omit [Fact (1 ≤ ENNReal.ofReal p)] in
private lemma w1_eq_sub (hp : 1 ≤ p) (k : ℕ) :
    w1 hp k = ((2 : ℂ) ^ (2 * k)) • deltaVec hp k - chiVec hp k 1 := by
  unfold w1 deltaVec chiVec
  rw [← embedBlk_sum, ← embedBlk_smul, ← embedBlk_sub]
  congr 1; funext x
  have hfull : (∑ s : H k, chi s x) = if x = 1 then (2 : ℂ) ^ (2 * k) else 0 := by
    have := sum_chi x
    simpa only [chi_comm] using this
  have hsplit : (∑ s ∈ Finset.univ.filter (· ≠ (1 : H k)), chi s x) + chi 1 x =
      ∑ s : H k, chi s x := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : H k)), add_comm]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext s; simp [Finset.mem_erase, Finset.mem_filter]
  simp only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, chi_one_left] at hsplit ⊢
  by_cases hx : x = 1
  · subst hx; simp only [↓reduceIte, mul_one] at hfull ⊢; rw [hfull] at hsplit
    linear_combination hsplit
  · simp only [hx, ↓reduceIte, mul_zero, zero_sub] at hfull ⊢; rw [hfull] at hsplit
    linear_combination hsplit

omit [Fact (1 ≤ ENNReal.ofReal p)] in
private lemma norm_w1_ge (hp : 1 ≤ p) {k : ℕ} (hk : 1 ≤ k) :
    (2 : ℝ) ^ (2 * k - 1) ≤ ‖w1 hp k‖ := by
  have h1 : ‖(w1 hp k) (eIdx ⟨k, 1⟩)‖ ≤ ‖w1 hp k‖ :=
    lp.norm_apply_le_norm (qP_ne_zero hp) (w1 hp k) (eIdx ⟨k, 1⟩)
  have hval : (w1 hp k) (eIdx ⟨k, 1⟩) = (2 : ℂ) ^ (2 * k) - 1 := by
    rw [w1_eq_sub, lp.coeFn_sub, lp.coeFn_smul]
    simp [deltaVec, chiVec, embedBlk_apply_self, chi_one]
  rw [hval] at h1
  have hnorm : ‖(2 : ℂ) ^ (2 * k) - 1‖ = (2 : ℝ) ^ (2 * k) - 1 := by
    have hcast : ((2 : ℂ) ^ (2 * k) - 1) = (((2 : ℝ) ^ (2 * k) - 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg]
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * k) := one_le_pow₀ (by norm_num)
    linarith
  rw [hnorm] at h1
  have h2 : (2 : ℝ) ^ (2 * k - 1) ≤ (2 : ℝ) ^ (2 * k) - 1 := by
    have hpow : (2 : ℝ) ^ (2 * k) = 2 * (2 : ℝ) ^ (2 * k - 1) := by
      have : 2 * k = (2 * k - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ, mul_comm]
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * k - 1) := one_le_pow₀ (by norm_num)
    linarith
  exact h2.trans h1

private lemma norm_w1_le (hp : 1 ≤ p) (k : ℕ) :
    ‖w1 hp k‖ ≤ 2 * (2 : ℝ) ^ (2 * k) := by
  rw [w1_eq_sub]
  have htri : ‖((2 : ℂ) ^ (2 * k)) • deltaVec hp k - chiVec hp k 1‖ ≤
      ‖((2 : ℂ) ^ (2 * k)) • deltaVec hp k‖ + ‖chiVec hp k 1‖ := norm_sub_le _ _
  rw [norm_smul, norm_deltaVec, mul_one, norm_chiVec] at htri
  have hnc : ‖(2 : ℂ) ^ (2 * k)‖ = (2 : ℝ) ^ (2 * k) := by simp
  rw [hnc] at htri
  have hrpow : ((2 : ℝ) ^ (2 * k)) ^ (1 / p) ≤ (2 : ℝ) ^ (2 * k) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * k) := one_le_pow₀ (by norm_num)
    have hle : (1 / p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hp
    calc ((2 : ℝ) ^ (2 * k)) ^ (1 / p) ≤ ((2 : ℝ) ^ (2 * k)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1 hle
      _ = (2 : ℝ) ^ (2 * k) := Real.rpow_one _
  linarith

omit [Fact (1 ≤ ENNReal.ofReal p)] in
private lemma w2_eq_embedBlk (hp : 1 ≤ p) (k : ℕ) :
    w2 hp k = embedBlk hp k (fun x => bent x - ((2 : ℂ) ^ k)⁻¹) := by
  unfold w2 chiVec
  have hsum :
      (∑ s ∈ Finset.univ.filter (· ≠ (1 : H k)), bent s • embedBlk hp k (fun x => chi s x)) =
      embedBlk hp k (fun x => ∑ s ∈ Finset.univ.filter (· ≠ (1 : H k)), bent s * chi s x) := by
    simp_rw [← embedBlk_smul]
    rw [← embedBlk_sum]
    congr 1; funext x
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hsum, ← embedBlk_smul]
  congr 1; funext x
  simp only [Pi.smul_apply, smul_eq_mul]
  have hsplit : (∑ s ∈ Finset.univ.filter (· ≠ (1 : H k)), bent s * chi s x) +
      bent (1 : H k) * chi 1 x = ∑ s : H k, bent s * chi s x := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : H k)), add_comm]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext s; simp [Finset.mem_erase, Finset.mem_filter]
  rw [sum_bent_mul_chi, bent_one (k := k), chi_one_left, mul_one] at hsplit
  have hsub : (∑ s ∈ Finset.univ.filter (· ≠ (1 : H k)), bent s * chi s x) =
      (2 : ℂ) ^ k * bent x - 1 := by linear_combination hsplit
  rw [hsub]
  have h2ne : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [h2ne]

omit [Fact (1 ≤ ENNReal.ofReal p)] in
private lemma norm_w2_le (hp : 1 ≤ p) {k : ℕ} (_hk : 1 ≤ k) :
    ‖w2 hp k‖ ≤ 2 * ((2 : ℝ) ^ (2 * k)) ^ (1 / p) := by
  rw [w2_eq_embedBlk, norm_embedBlk]
  have hpt : ∀ x : H k, ‖bent x - ((2 : ℂ) ^ k)⁻¹‖ ^ p ≤ (2 : ℝ) ^ p := by
    intro x
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ (by linarith)
    calc ‖bent x - ((2 : ℂ) ^ k)⁻¹‖
        ≤ ‖bent x‖ + ‖((2 : ℂ) ^ k)⁻¹‖ := norm_sub_le _ _
      _ = 1 + ((2 : ℝ) ^ k)⁻¹ := by simp [norm_bent]
      _ ≤ 1 + 1 := by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          have : ((2 : ℝ) ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
          linarith
      _ = 2 := by norm_num
  have hsum : (∑ x : H k, ‖bent x - ((2 : ℂ) ^ k)⁻¹‖ ^ p) ≤
      (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ p := by
    calc (∑ x : H k, ‖bent x - ((2 : ℂ) ^ k)⁻¹‖ ^ p)
        ≤ ∑ _x : H k, (2 : ℝ) ^ p := Finset.sum_le_sum fun x _ => hpt x
      _ = (Fintype.card (H k) : ℝ) * (2 : ℝ) ^ p := by simp
      _ = (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ p := by rw [card_H]; push_cast; rfl
  calc (∑ x : H k, ‖bent x - ((2 : ℂ) ^ k)⁻¹‖ ^ p) ^ (1 / p)
      ≤ ((2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) hsum (by positivity)
    _ = ((2 : ℝ) ^ (2 * k)) ^ (1 / p) * ((2 : ℝ) ^ p) ^ (1 / p) :=
        Real.mul_rpow (by positivity) (by positivity)
    _ = 2 * ((2 : ℝ) ^ (2 * k)) ^ (1 / p) := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_one_div_cancel (by linarith : p ≠ 0),
          Real.rpow_one, mul_comm]

omit [Fact (1 ≤ ENNReal.ofReal p)] in
private lemma norm_w2_ge (hp : 1 ≤ p) {k : ℕ} (hk : 1 ≤ k) :
    (1 / 2 : ℝ) * ((2 : ℝ) ^ (2 * k)) ^ (1 / p) ≤ ‖w2 hp k‖ := by
  rw [w2_eq_embedBlk, norm_embedBlk]
  have h2k : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hinv : ((2 : ℝ) ^ k)⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) h2k
  have hpt : ∀ x : H k, (1 / 2 : ℝ) ^ p ≤ ‖bent x - ((2 : ℂ) ^ k)⁻¹‖ ^ p := by
    intro x
    refine Real.rpow_le_rpow (by norm_num) ?_ (by linarith)
    have hrev : ‖bent x‖ - ‖((2 : ℂ) ^ k)⁻¹‖ ≤ ‖bent x - ((2 : ℂ) ^ k)⁻¹‖ :=
      norm_sub_norm_le _ _
    simp only [norm_bent, norm_inv, norm_pow, Complex.norm_ofNat] at hrev
    linarith
  have hsum : (2 : ℝ) ^ (2 * k) * (1 / 2 : ℝ) ^ p ≤
      ∑ x : H k, ‖bent x - ((2 : ℂ) ^ k)⁻¹‖ ^ p := by
    calc (2 : ℝ) ^ (2 * k) * (1 / 2 : ℝ) ^ p
        = (Fintype.card (H k) : ℝ) * (1 / 2 : ℝ) ^ p := by rw [card_H]; push_cast; rfl
      _ = ∑ _x : H k, (1 / 2 : ℝ) ^ p := by simp
      _ ≤ ∑ x : H k, ‖bent x - ((2 : ℂ) ^ k)⁻¹‖ ^ p := Finset.sum_le_sum fun x _ => hpt x
  calc (1 / 2 : ℝ) * ((2 : ℝ) ^ (2 * k)) ^ (1 / p)
      = ((2 : ℝ) ^ (2 * k)) ^ (1 / p) * ((1 / 2 : ℝ) ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
            mul_one_div_cancel (by linarith : p ≠ 0), Real.rpow_one, mul_comm]
    _ = ((2 : ℝ) ^ (2 * k) * (1 / 2 : ℝ) ^ p) ^ (1 / p) :=
          (Real.mul_rpow (by positivity) (by positivity)).symm
    _ ≤ (∑ x : H k, ‖bent x - ((2 : ℂ) ^ k)⁻¹‖ ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (by positivity) hsum (by positivity)

/-! ### Part 4: Fourier projection and uniqueness of irreducible components -/

private def iota (k : ℕ) (x : H k) : G :=
  fun k' => if h : k' = k then h ▸ x else 1

private lemma iota_self (k : ℕ) (x : H k) : iota k x k = x := by
  simp [iota]

private lemma iota_ne {k k' : ℕ} (h : k' ≠ k) (x : H k) : iota k x k' = 1 := by
  simp [iota, h]

private noncomputable def projQ (hp : 1 ≤ p) (k : ℕ) (s : H k) : LpC p →ₗ[ℂ] LpC p :=
  ((2 : ℂ) ^ (2 * k))⁻¹ •
    ∑ x : H k, chi s x • ((counterRep hp).act (iota k x)).toLinearMap

private noncomputable def coeff (_hp : 1 ≤ p) (k : ℕ) (s : H k) (z : LpC p) : ℂ :=
  ((2 : ℂ) ^ (2 * k))⁻¹ * ∑ t : H k, chi s t * z (eIdx ⟨k, t⟩)

private lemma projQ_apply (hp : 1 ≤ p) (k : ℕ) (s : H k) (z : LpC p) :
    projQ hp k s z =
      ((2 : ℂ) ^ (2 * k))⁻¹ • ∑ x : H k, chi s x • (counterRep hp).act (iota k x) z := by
  simp [projQ, LinearMap.sum_apply]

private lemma projQ_mem_orbitSpan (hp : 1 ≤ p) (k : ℕ) (s : H k) (z : LpC p) :
    projQ hp k s z ∈ orbitSpan (counterRep hp) z := by
  rw [projQ_apply]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun x _ => ?_)
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨iota k x, rfl⟩)

private lemma projQ_eq_coeff_smul_chiVec (hp : 1 ≤ p) (k : ℕ) {s : H k} (hs : s ≠ 1) (z : LpC p) :
    projQ hp k s z = coeff hp k s z • chiVec hp k s := by
  ext n
  obtain ⟨⟨k', y⟩, rfl⟩ := eIdx.surjective n
  rw [projQ_apply, lp.coeFn_smul, lp.coeFn_sum, lp.coeFn_smul]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, lp.coeFn_smul]
  by_cases hk : k' = k
  · subst hk
    rw [chiVec, embedBlk_apply_self]
    simp only [counterRep, actLI, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      actFun_apply, perm_eIdx, iota_self]
    rw [coeff, mul_assoc]
    congr 1
    rw [Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulRight y) _ _ ?_
    intro x
    change chi s x * z (eIdx ⟨k', x * y⟩) = chi s (x * y) * z (eIdx ⟨k', x * y⟩) * chi s y
    rw [chi_mul]
    have hsq : chi s y * chi s y = 1 := sign_mul_self _
    linear_combination -(chi s x * z (eIdx ⟨k', x * y⟩)) * hsq
  · rw [chiVec, embedBlk_apply_ne hp hk, mul_zero]
    simp only [counterRep, actLI, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      actFun_apply, perm_eIdx, iota_ne hk, one_mul]
    rw [← Finset.sum_mul, sum_chi, if_neg hs, zero_mul, mul_zero]

private lemma projQ_chiVec (hp : 1 ≤ p) (k : ℕ) {s : H k} (hs : s ≠ 1) (t : H k) :
    projQ hp k s (chiVec hp k t) = if t = s then chiVec hp k s else 0 := by
  rw [projQ_eq_coeff_smul_chiVec hp k hs]
  have hcoeff : coeff hp k s (chiVec hp k t) = if t = s then 1 else 0 := by
    unfold coeff
    simp only [chiVec, embedBlk_apply_self]
    have hmul : ∀ x : H k, chi s x * chi t x = chi (s * t) x := by
      intro x
      rw [chi_comm s x, chi_comm t x, chi_comm (s * t) x, chi_mul]
    simp_rw [hmul, sum_chi]
    have hst : s * t = 1 ↔ t = s := by
      constructor
      · intro h
        have := congrArg (s * ·) h
        simpa [← mul_assoc, H_mul_self] using this
      · rintro rfl; exact H_mul_self t
    simp only [hst]
    split_ifs
    · exact inv_mul_cancel₀ (pow_ne_zero _ (by norm_num))
    · simp
  rw [hcoeff]
  split_ifs <;> simp

omit [Fact (1 ≤ ENNReal.ofReal p)] in
private lemma coeff_ne_zero_of_close (hp : 1 ≤ p) (k : ℕ) (s : H k) {v : LpC p}
    (hv : ‖v - deltaVec hp k‖ < ((2 : ℝ) ^ (2 * k))⁻¹) :
    coeff hp k s v ≠ 0 := by
  have hd : coeff hp k s (deltaVec hp k) = ((2 : ℂ) ^ (2 * k))⁻¹ := by
    unfold coeff deltaVec
    simp only [embedBlk_apply_self, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, chi_one, mul_one]
  have hdiff : coeff hp k s v - coeff hp k s (deltaVec hp k) =
      coeff hp k s (v - deltaVec hp k) := by
    unfold coeff
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun t _ => ?_
    rw [lp.coeFn_sub, Pi.sub_apply, mul_sub]
  have hbound : ‖coeff hp k s (v - deltaVec hp k)‖ ≤ ‖v - deltaVec hp k‖ := by
    unfold coeff
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_ofNat]
    calc ((2 : ℝ) ^ (2 * k))⁻¹ * ‖∑ t : H k, chi s t * (v - deltaVec hp k) (eIdx ⟨k, t⟩)‖
        ≤ ((2 : ℝ) ^ (2 * k))⁻¹ * ∑ t : H k, ‖chi s t * (v - deltaVec hp k) (eIdx ⟨k, t⟩)‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ ((2 : ℝ) ^ (2 * k))⁻¹ * ∑ _t : H k, ‖v - deltaVec hp k‖ := by
          gcongr with t _
          rw [norm_mul, norm_chi, one_mul]
          exact lp.norm_apply_le_norm (qP_ne_zero hp) _ _
      _ = ‖v - deltaVec hp k‖ := by
          simp only [Finset.sum_const, Finset.card_univ, card_H, nsmul_eq_mul,
            Nat.cast_pow, Nat.cast_ofNat]
          rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (by norm_num)), one_mul]
  intro hzero
  rw [hzero, zero_sub, hd] at hdiff
  have hnd : ‖coeff hp k s (v - deltaVec hp k)‖ = ((2 : ℝ) ^ (2 * k))⁻¹ := by
    rw [← hdiff, norm_neg]
    simp
  linarith

private lemma chiVec_mem_orbitSpan_of_close (hp : 1 ≤ p) (k : ℕ) {s : H k} (hs : s ≠ 1) {v : LpC p}
    (hv : ‖v - deltaVec hp k‖ < ((2 : ℝ) ^ (2 * k))⁻¹) :
    chiVec hp k s ∈ orbitSpan (counterRep hp) v := by
  have hmem := projQ_mem_orbitSpan hp k s v
  rw [projQ_eq_coeff_smul_chiVec hp k hs] at hmem
  have hc := coeff_ne_zero_of_close hp k s hv
  have := Submodule.smul_mem _ (coeff hp k s v)⁻¹ hmem
  rwa [inv_smul_smul₀ hc] at this

private lemma irred_act_eq_pm (hp : 1 ≤ p) {U : Submodule ℂ (LpC p)}
    (hU : IsIrreducible (counterRep hp) U) (g : G) :
    (∀ u ∈ U, (counterRep hp).act g u = u) ∨ (∀ u ∈ U, (counterRep hp).act g u = -u) := by
  let π := counterRep hp
  let Upos : Submodule ℂ (LpC p) :=
    { carrier := {u | u ∈ U ∧ π.act g u = u}
      add_mem' := fun {a b} ha hb => ⟨U.add_mem ha.1 hb.1, by rw [map_add, ha.2, hb.2]⟩
      zero_mem' := ⟨U.zero_mem, map_zero _⟩
      smul_mem' := fun c {a} ha => ⟨U.smul_mem c ha.1, by rw [map_smul, ha.2]⟩ }
  let Uneg : Submodule ℂ (LpC p) :=
    { carrier := {u | u ∈ U ∧ π.act g u = -u}
      add_mem' := fun {a b} ha hb => ⟨U.add_mem ha.1 hb.1, by rw [map_add, ha.2, hb.2, neg_add]⟩
      zero_mem' := ⟨U.zero_mem, by simp⟩
      smul_mem' := fun c {a} ha => ⟨U.smul_mem c ha.1, by rw [map_smul, ha.2, smul_neg]⟩ }
  have hpos_inv : IsInvariant π Upos := by
    intro h u hu
    refine ⟨hU.1 h u hu.1, ?_⟩
    rw [← π.map_mul, mul_comm g h, π.map_mul, hu.2]
  have hneg_inv : IsInvariant π Uneg := by
    intro h u hu
    refine ⟨hU.1 h u hu.1, ?_⟩
    rw [← π.map_mul, mul_comm g h, π.map_mul, hu.2, map_neg]
  have hpos_le : Upos ≤ U := fun _ hu => hu.1
  have hneg_le : Uneg ≤ U := fun _ hu => hu.1
  rcases hU.2.2 Upos hpos_inv hpos_le with hpos_bot | hpos_eq
  · rcases hU.2.2 Uneg hneg_inv hneg_le with hneg_bot | hneg_eq
    · exfalso
      have hne : ∃ u ∈ U, u ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hU.2.1 ((Submodule.eq_bot_iff U).2 hall)
      rcases hne with ⟨u, hu, hu0⟩
      have hinv : π.act g (π.act g u) = u := by
        rw [← π.map_mul, G_mul_self, π.map_one]
      have hp_mem : u + π.act g u ∈ Upos :=
        ⟨U.add_mem hu (hU.1 g u hu), by rw [map_add, hinv, add_comm]⟩
      have hn_mem : u - π.act g u ∈ Uneg :=
        ⟨U.sub_mem hu (hU.1 g u hu), by rw [map_sub, hinv, neg_sub]⟩
      rw [hpos_bot, Submodule.mem_bot] at hp_mem
      rw [hneg_bot, Submodule.mem_bot] at hn_mem
      have h2u : (2 : ℂ) • u = 0 := by
        have := congrArg₂ (· + ·) hp_mem hn_mem
        simpa [two_smul, sub_eq_add_neg, add_assoc] using this
      exact hu0 ((smul_eq_zero.1 h2u).resolve_left (by norm_num))
    · right
      intro u hu
      have : u ∈ Uneg := hneg_eq.symm ▸ hu
      exact this.2
  · left
    intro u hu
    have : u ∈ Upos := hpos_eq.symm ▸ hu
    exact this.2

private lemma irred_projQ (hp : 1 ≤ p) {U : Submodule ℂ (LpC p)}
    (hU : IsIrreducible (counterRep hp) U) (k : ℕ) {s : H k} (hs : s ≠ 1) :
    (∀ u ∈ U, projQ hp k s u = 0) ∨ U = Submodule.span ℂ {chiVec hp k s} := by
  classical
  let ε : H k → ℂ := fun x =>
    if ∀ u ∈ U, (counterRep hp).act (iota k x) u = u then 1 else -1
  have hact : ∀ x : H k, ∀ u ∈ U, (counterRep hp).act (iota k x) u = ε x • u := by
    intro x u hu
    dsimp [ε]
    split_ifs with h
    · rw [one_smul]; exact h u hu
    · rw [neg_one_smul]
      exact (irred_act_eq_pm hp hU (iota k x)).resolve_left h u hu
  let c : ℂ := ((2 : ℂ) ^ (2 * k))⁻¹ * ∑ x : H k, chi s x * ε x
  have hQ : ∀ u ∈ U, projQ hp k s u = c • u := by
    intro u hu
    rw [projQ_apply]
    have hsum : (∑ x : H k, chi s x • (counterRep hp).act (iota k x) u) =
        (∑ x : H k, chi s x * ε x) • u := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hact x u hu, smul_smul]
    rw [hsum, smul_smul]
  by_cases hc : c = 0
  · left; intro u hu; rw [hQ u hu, hc, zero_smul]
  · right
    have hne : ∃ u ∈ U, u ≠ 0 := by
      by_contra hall; push Not at hall
      exact hU.2.1 ((Submodule.eq_bot_iff U).2 hall)
    rcases hne with ⟨u, hu, hu0⟩
    have hEq := hQ u hu
    rw [projQ_eq_coeff_smul_chiVec hp k hs] at hEq
    have hcoeff_ne : coeff hp k s u ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hEq
      exact hu0 ((smul_eq_zero.1 hEq.symm).resolve_left hc)
    have hchi_mem : chiVec hp k s ∈ U := by
      have : chiVec hp k s = (coeff hp k s u)⁻¹ • (c • u) := by
        rw [← hEq, inv_smul_smul₀ hcoeff_ne]
      rw [this]
      exact U.smul_mem _ (U.smul_mem _ hu)
    let L : Submodule ℂ (LpC p) := Submodule.span ℂ {chiVec hp k s}
    have hL_le : L ≤ U := Submodule.span_le.2 (Set.singleton_subset_iff.2 hchi_mem)
    have hL_inv : IsInvariant (counterRep hp) L := by
      intro g z hz
      rw [Submodule.mem_span_singleton] at hz ⊢
      rcases hz with ⟨a, rfl⟩
      refine ⟨a * chi s (g k), ?_⟩
      rw [map_smul, act_chiVec, smul_smul, mul_comm]
    have hL_ne : L ≠ ⊥ := by
      intro hbot
      have : chiVec hp k s ∈ (⊥ : Submodule ℂ (LpC p)) :=
        hbot ▸ Submodule.subset_span (Set.mem_singleton _)
      exact chiVec_ne_zero hp k s ((Submodule.mem_bot ℂ).1 this)
    exact ((hU.2.2 L hL_inv hL_le).resolve_left hL_ne).symm

/-! ### Part 5: `lqNorm` homogeneity and positivity -/

private lemma lqNorm_smul {n : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q) {c : ℝ} (hc : 0 ≤ c) (a : Fin n → ℝ) :
    lqNorm q (fun i => c * a i) = c * lqNorm q a := by
  unfold lqNorm
  split_ifs with htop
  · by_cases hn : n = 0
    · subst hn; simp
    · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
      have hsup : (Finset.univ.sup (fun i : Fin n => Real.toNNReal |c * a i|)) =
          Real.toNNReal c * Finset.univ.sup (fun i : Fin n => Real.toNNReal |a i|) := by
        apply le_antisymm
        · refine Finset.sup_le fun i _ => ?_
          rw [abs_mul, abs_of_nonneg hc, Real.toNNReal_mul hc]
          exact mul_le_mul_of_nonneg_left
            (Finset.le_sup (f := fun j : Fin n => Real.toNNReal |a j|) (Finset.mem_univ i))
            zero_le
        · by_cases hc0 : c = 0
          · subst hc0; simp
          · rcases Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
              (fun i : Fin n => Real.toNNReal |a i|) with ⟨i₀, hi₀, hsup_eq⟩
            rw [hsup_eq, ← Real.toNNReal_mul hc]
            have heq : c * |a i₀| = |c * a i₀| := by rw [abs_mul, abs_of_nonneg hc]
            rw [heq]
            exact Finset.le_sup (f := fun j : Fin n => Real.toNNReal |c * a j|) hi₀
      rw [hsup, NNReal.coe_mul, Real.coe_toNNReal c hc]
  · have hq_pos : 0 < q.toReal := by
      have : (1 : ℝ) ≤ q.toReal := by
        simpa using ENNReal.toReal_mono htop hq
      linarith
    have hsum : (∑ i : Fin n, |c * a i| ^ q.toReal) =
        c ^ q.toReal * ∑ i : Fin n, |a i| ^ q.toReal := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [abs_mul, abs_of_nonneg hc, Real.mul_rpow hc (abs_nonneg _)]
    rw [hsum, Real.mul_rpow (Real.rpow_nonneg hc _) (Finset.sum_nonneg fun _ _ => by positivity),
      ← Real.rpow_mul hc, mul_one_div_cancel (ne_of_gt hq_pos), Real.rpow_one]

private lemma lqNorm_pos_of_pos {n : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q) (a : Fin n → ℝ)
    {i₀ : Fin n} (hi₀ : 0 < a i₀) : 0 < lqNorm q a := by
  unfold lqNorm
  split_ifs with htop
  · have hle : Real.toNNReal |a i₀| ≤
        Finset.univ.sup (fun i : Fin n => Real.toNNReal |a i|) :=
      Finset.le_sup (f := fun i : Fin n => Real.toNNReal |a i|) (Finset.mem_univ i₀)
    have hpos : (0 : ℝ) < (Real.toNNReal |a i₀| : ℝ) := by
      rw [Real.coe_toNNReal _ (abs_nonneg _), abs_of_pos hi₀]; exact hi₀
    exact lt_of_lt_of_le hpos (NNReal.coe_le_coe.2 hle)
  · have hq_pos : 0 < q.toReal := by
      have : (1 : ℝ) ≤ q.toReal := by
        simpa using ENNReal.toReal_mono htop hq
      linarith
    refine Real.rpow_pos_of_pos ?_ _
    refine lt_of_lt_of_le (Real.rpow_pos_of_pos (abs_pos.2 (ne_of_gt hi₀)) q.toReal) ?_
    exact Finset.single_le_sum (fun i _ => Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ i₀)

/-! ### Part 6: Disproof for all `1 ≤ p < ∞`, `p ≠ 2` -/

private lemma exists_ne_one_H {k : ℕ} (hk : 1 ≤ k) : ∃ s : H k, s ≠ 1 := by
  let u : B k := fun _ => 1
  refine ⟨Multiplicative.ofAdd (u, 0), ?_⟩
  intro h
  have := congrArg (fun z : H k => (Multiplicative.toAdd z).1 ⟨0, hk⟩) h
  norm_num [u] at this

private lemma exists_sum_of_mem_iSup_finset {n : ℕ} (V : Fin n → Submodule ℂ (LpC p))
    (t : Finset (Fin n)) {x : LpC p} (hx : x ∈ ⨆ i ∈ t, V i) :
    ∃ g : Fin n → LpC p, (∀ i ∈ t, g i ∈ V i) ∧ ∑ i ∈ t, g i = x := by
  classical
  induction t using Finset.induction_on generalizing x with
  | empty =>
    simp only [Finset.notMem_empty, iSup_false, iSup_bot, Submodule.mem_bot] at hx
    exact ⟨fun _ => 0, fun _ hi => (Finset.notMem_empty _ hi).elim, by simp [hx]⟩
  | insert a t ha ih =>
    have hbi : (⨆ i ∈ insert a t, V i) = V a ⊔ ⨆ i ∈ t, V i := by
      simp only [Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
    rw [hbi, Submodule.mem_sup] at hx
    rcases hx with ⟨y, hy, z, hz, rfl⟩
    rcases ih hz with ⟨g, hg_mem, hg_sum⟩
    refine ⟨fun i => if i = a then y else g i, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hit
      · simpa using hy
      · have hia : i ≠ a := fun h => ha (h ▸ hit)
        simpa [hia] using hg_mem i hit
    · rw [Finset.sum_insert ha, if_pos rfl]
      congr 1
      calc ∑ i ∈ t, (if i = a then y else g i) = ∑ i ∈ t, g i :=
            Finset.sum_congr rfl fun i hi => if_neg (fun (h : i = a) => ha (h ▸ hi))
        _ = z := hg_sum

private lemma not_hasUniformIrredEquiv (hp : 1 ≤ p) (hp2 : p ≠ 2) :
    ¬ HasUniformIrredEquiv (LpC p) := by
  intro hprop
  rcases hprop G (counterRep hp) with ⟨K, Y, hK, hY_dense, _, hY⟩
  let δ : ℝ := |1 - 2 / p|
  have hδ_pos : 0 < δ := by
    refine abs_pos.2 ?_
    intro h0
    apply hp2
    have h1 : (2 : ℝ) / p = 1 := by linarith
    have hp0 : p ≠ 0 := by linarith
    field_simp [hp0] at h1
    linarith
  have hbase : (1 : ℝ) < (2 : ℝ) ^ δ := Real.one_lt_rpow (by norm_num) hδ_pos
  have hlim := tendsto_pow_atTop_atTop_of_one_lt hbase
  rcases (Filter.tendsto_atTop.1 hlim (max (4 * K) 2 + 1)).exists with ⟨k₀, hk₀⟩
  let k : ℕ := max k₀ 1
  have hk1 : 1 ≤ k := le_max_right _ _
  have hk_gt : 4 * K < (2 : ℝ) ^ ((k : ℝ) * δ) := by
    have h1 : ((2 : ℝ) ^ δ) ^ k₀ ≤ ((2 : ℝ) ^ δ) ^ k :=
      pow_le_pow_right₀ (le_of_lt hbase) (le_max_left _ _)
    have h2 : ((2 : ℝ) ^ δ) ^ k = (2 : ℝ) ^ ((k : ℝ) * δ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
    have h3 : 4 * K ≤ max (4 * K) 2 := le_max_left _ _
    linarith
  have hε_pos : (0 : ℝ) < ((2 : ℝ) ^ (2 * k))⁻¹ := by positivity
  rcases Metric.dense_iff.1 hY_dense (deltaVec hp k) _ hε_pos with ⟨v, hv_dist, hvY⟩
  rw [Metric.mem_ball, dist_eq_norm] at hv_dist
  rcases hY v hvY with ⟨n, V, q, K₁, K₂, hq, hK₁, hK₂, hK12, hVirr, _hVindep, hVsup, hbounds⟩
  have hex_idx : ∀ s : H k, s ≠ 1 → ∃ i : Fin n, V i = Submodule.span ℂ {chiVec hp k s} := by
    intro s hs
    have hmem : chiVec hp k s ∈ ⨆ i ∈ (Finset.univ : Finset (Fin n)), V i := by
      simpa [hVsup] using chiVec_mem_orbitSpan_of_close hp k hs hv_dist
    rcases exists_sum_of_mem_iSup_finset V Finset.univ hmem with ⟨g, hg_mem, hg_sum⟩
    have hQ : ∑ i : Fin n, projQ hp k s (g i) = chiVec hp k s := by
      rw [← map_sum, hg_sum, projQ_chiVec hp k hs s, if_pos rfl]
    have hne : ∃ i : Fin n, projQ hp k s (g i) ≠ 0 := by
      by_contra hall; push Not at hall
      rw [Finset.sum_eq_zero (fun i _ => hall i)] at hQ
      exact chiVec_ne_zero hp k s hQ.symm
    rcases hne with ⟨i, hi⟩
    exact ⟨i, (irred_projQ hp (hVirr i) k hs).resolve_left
      fun h0 => hi (h0 (g i) (hg_mem i (Finset.mem_univ i)))⟩
  classical
  rcases exists_ne_one_H hk1 with ⟨s₀, hs₀⟩
  let Sset : Finset (H k) := Finset.univ.filter (fun s : H k => s ≠ 1)
  let idx : H k → Fin n := fun s =>
    if hs : s ≠ 1 then (hex_idx s hs).choose else (hex_idx s₀ hs₀).choose
  have hV_idx : ∀ s ∈ Sset, V (idx s) = Submodule.span ℂ {chiVec hp k s} := by
    intro s hs
    have hne : s ≠ 1 := (Finset.mem_filter.1 hs).2
    simp only [idx, dif_pos hne]
    exact (hex_idx s hne).choose_spec
  have hidx_inj : Set.InjOn idx (Sset : Set (H k)) := by
    intro s hs t ht heq
    have hs1 : s ≠ 1 := (Finset.mem_filter.1 hs).2
    have hmem : chiVec hp k t ∈ Submodule.span ℂ {chiVec hp k s} := by
      rw [← hV_idx s hs, heq, hV_idx t ht]
      exact Submodule.subset_span (Set.mem_singleton _)
    rw [Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨a, ha⟩
    by_contra hst
    have hQ := congrArg (projQ hp k s) ha
    rw [map_smul, projQ_chiVec hp k hs1 s, if_pos rfl, projQ_chiVec hp k hs1 t,
      if_neg (Ne.symm hst)] at hQ
    have ha0 : a = 0 := (smul_eq_zero.1 hQ).resolve_right (chiVec_ne_zero hp k s)
    rw [ha0, zero_smul] at ha
    exact chiVec_ne_zero hp k t ha.symm
  let f1 : Fin n → LpC p := fun i =>
    if h : ∃ s ∈ Sset, idx s = i then chiVec hp k h.choose else 0
  let f2 : Fin n → LpC p := fun i =>
    if h : ∃ s ∈ Sset, idx s = i then
      (((2 : ℂ) ^ k)⁻¹ * bent h.choose) • chiVec hp k h.choose
    else 0
  have hf1_mem : ∀ i, f1 i ∈ V i := by
    intro i
    dsimp [f1]
    split_ifs with h
    · set s := h.choose
      have hs : s ∈ Sset := h.choose_spec.1
      have heq : idx s = i := h.choose_spec.2
      rw [← heq, hV_idx s hs]
      exact Submodule.subset_span (Set.mem_singleton _)
    · exact (V i).zero_mem
  have hf2_mem : ∀ i, f2 i ∈ V i := by
    intro i
    dsimp [f2]
    split_ifs with h
    · set s := h.choose
      have hs : s ∈ Sset := h.choose_spec.1
      have heq : idx s = i := h.choose_spec.2
      rw [← heq, hV_idx s hs]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · exact (V i).zero_mem
  have hf1_at : ∀ s ∈ Sset, f1 (idx s) = chiVec hp k s := by
    intro s hs
    have h : ∃ t ∈ Sset, idx t = idx s := ⟨s, hs, rfl⟩
    simp only [f1, dif_pos h]
    rcases h.choose_spec with ⟨ht, heq⟩
    rw [hidx_inj ht hs heq]
  have hf2_at : ∀ s ∈ Sset,
      f2 (idx s) = (((2 : ℂ) ^ k)⁻¹ * bent s) • chiVec hp k s := by
    intro s hs
    have h : ∃ t ∈ Sset, idx t = idx s := ⟨s, hs, rfl⟩
    simp only [f2, dif_pos h]
    rcases h.choose_spec with ⟨ht, heq⟩
    rw [hidx_inj ht hs heq]
  have hsum_f1 : ∑ i : Fin n, f1 i = w1 hp k := by
    have hzero : ∀ i ∈ (Finset.univ : Finset (Fin n)), i ∉ Sset.image idx → f1 i = 0 := by
      intro i _ hi
      dsimp [f1]
      rw [dif_neg]
      rintro ⟨s, hs, rfl⟩
      exact hi (Finset.mem_image_of_mem idx hs)
    rw [← Finset.sum_subset (Finset.subset_univ (Sset.image idx)) hzero]
    rw [Finset.sum_image hidx_inj]
    exact Finset.sum_congr rfl fun s hs => hf1_at s hs
  have hsum_f2 : ∑ i : Fin n, f2 i = w2 hp k := by
    have hzero : ∀ i ∈ (Finset.univ : Finset (Fin n)), i ∉ Sset.image idx → f2 i = 0 := by
      intro i _ hi
      dsimp [f2]
      rw [dif_neg]
      rintro ⟨s, hs, rfl⟩
      exact hi (Finset.mem_image_of_mem idx hs)
    rw [← Finset.sum_subset (Finset.subset_univ (Sset.image idx)) hzero]
    rw [Finset.sum_image hidx_inj]
    simp only [w2, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [hf2_at s hs, smul_smul]
  have hnorm_f2 : ∀ i : Fin n, ‖f2 i‖ = ((2 : ℝ) ^ k)⁻¹ * ‖f1 i‖ := by
    intro i
    dsimp [f1, f2]
    split_ifs with h
    · rw [norm_smul, norm_mul, norm_inv, norm_pow, Complex.norm_ofNat, norm_bent, mul_one]
    · simp
  let N1 : ℝ := lqNorm q (fun i => ‖f1 i‖)
  have hN2 : lqNorm q (fun i => ‖f2 i‖) = ((2 : ℝ) ^ k)⁻¹ * N1 := by
    have : (fun i => ‖f2 i‖) = fun i => ((2 : ℝ) ^ k)⁻¹ * ‖f1 i‖ := funext hnorm_f2
    rw [this, lqNorm_smul hq (by positivity)]
  have hs₀_mem : s₀ ∈ Sset := Finset.mem_filter.2 ⟨Finset.mem_univ _, hs₀⟩
  have hN1_pos : 0 < N1 := by
    refine lqNorm_pos_of_pos hq (fun i => ‖f1 i‖) (i₀ := idx s₀) ?_
    rw [hf1_at s₀ hs₀_mem, norm_chiVec]
    positivity
  rcases hbounds (w1 hp k) f1 hf1_mem hsum_f1 with ⟨h1_lo, h1_hi⟩
  rcases hbounds (w2 hp k) f2 hf2_mem hsum_f2 with ⟨h2_lo, h2_hi⟩
  rw [hN2] at h2_lo h2_hi
  have hrpow_eq : ((2 : ℝ) ^ (2 * k)) ^ (1 / p) = (2 : ℝ) ^ ((k : ℝ) * (2 / p)) := by
    rw [← Real.rpow_natCast (2 : ℝ) (2 * k), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; push_cast; ring
  have hpow2k : (2 : ℝ) ^ (2 * k) = (2 : ℝ) ^ ((k : ℝ) * 2) := by
    rw [← Real.rpow_natCast (2 : ℝ) (2 * k)]
    congr 1; push_cast; ring
  have hpowk : (2 : ℝ) ^ k = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast 2 k).symm
  -- Split on `p > 2` vs `p < 2`
  rcases lt_or_gt_of_ne hp2 with hlt | hgt
  · -- Case `1 ≤ p < 2`: `δ = 2 / p - 1`
    have hδ_eq : δ = 2 / p - 1 := by
      have hsub : 1 - 2 / p < 0 := by
        have : (1 : ℝ) < 2 / p := by rw [one_lt_div (by linarith)]; exact hlt
        linarith
      rw [show δ = |1 - 2 / p| from rfl, abs_of_neg hsub]; ring
    have hchain : (1 / 2 : ℝ) * ((2 : ℝ) ^ (2 * k)) ^ (1 / p) ≤
        K * ((2 : ℝ) ^ k)⁻¹ * (2 * (2 : ℝ) ^ (2 * k)) := by
      have hstep1 : ‖w2 hp k‖ ≤ K₂ * (((2 : ℝ) ^ k)⁻¹ * N1) := h2_hi
      have hstep2 : N1 ≤ K₁ * ‖w1 hp k‖ := by
        have := mul_le_mul_of_nonneg_left h1_lo (le_of_lt hK₁)
        rwa [← mul_assoc, mul_one_div_cancel (ne_of_gt hK₁), one_mul] at this
      have hstep3 : K₂ * (((2 : ℝ) ^ k)⁻¹ * N1) ≤ K * ((2 : ℝ) ^ k)⁻¹ * ‖w1 hp k‖ := by
        calc K₂ * (((2 : ℝ) ^ k)⁻¹ * N1)
            ≤ K₂ * (((2 : ℝ) ^ k)⁻¹ * (K₁ * ‖w1 hp k‖)) := by gcongr
          _ = (K₁ * K₂) * ((2 : ℝ) ^ k)⁻¹ * ‖w1 hp k‖ := by ring
          _ ≤ K * ((2 : ℝ) ^ k)⁻¹ * ‖w1 hp k‖ := by gcongr
      calc (1 / 2 : ℝ) * ((2 : ℝ) ^ (2 * k)) ^ (1 / p)
          ≤ ‖w2 hp k‖ := norm_w2_ge hp hk1
        _ ≤ K * ((2 : ℝ) ^ k)⁻¹ * ‖w1 hp k‖ := hstep1.trans hstep3
        _ ≤ K * ((2 : ℝ) ^ k)⁻¹ * (2 * (2 : ℝ) ^ (2 * k)) := by gcongr; exact norm_w1_le hp k
    have hsimp : ((2 : ℝ) ^ k)⁻¹ * (2 * (2 : ℝ) ^ (2 * k)) = 2 * (2 : ℝ) ^ k := by
      rw [show 2 * k = k + k from two_mul k, pow_add]
      have hne : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [hne]
    rw [mul_assoc, hsimp, hrpow_eq, hpowk] at hchain
    have hle : (2 : ℝ) ^ ((k : ℝ) * δ) ≤ 4 * K := by
      have hsplit : (2 : ℝ) ^ ((k : ℝ) * (2 / p)) =
          (2 : ℝ) ^ ((k : ℝ) * δ) * (2 : ℝ) ^ (k : ℝ) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), hδ_eq]
        congr 1; ring
      rw [hsplit] at hchain
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (k : ℝ) := by positivity
      have hmul : (2 : ℝ) ^ ((k : ℝ) * δ) * (2 : ℝ) ^ (k : ℝ) ≤ (4 * K) * (2 : ℝ) ^ (k : ℝ) := by
        linarith only [hchain]
      exact le_of_mul_le_mul_right hmul hpos
    exact not_lt_of_ge hle hk_gt
  · -- Case `2 < p`: `δ = 1 - 2 / p`
    have hδ_eq : δ = 1 - 2 / p := by
      have hsub : 0 < 1 - 2 / p := by
        have : (2 : ℝ) / p < 1 := by rw [div_lt_one (by linarith)]; exact hgt
        linarith
      rw [show δ = |1 - 2 / p| from rfl, abs_of_pos hsub]
    have hchain : (2 : ℝ) ^ (2 * k - 1) ≤
        K * (2 : ℝ) ^ k * (2 * ((2 : ℝ) ^ (2 * k)) ^ (1 / p)) := by
      have hstep1 : ‖w1 hp k‖ ≤ K₂ * N1 := h1_hi
      have hstep2 : N1 ≤ K₁ * (2 : ℝ) ^ k * ‖w2 hp k‖ := by
        have hposK : 0 ≤ K₁ * (2 : ℝ) ^ k := mul_nonneg (le_of_lt hK₁) (by positivity)
        have := mul_le_mul_of_nonneg_left h2_lo hposK
        have hne1 : K₁ ≠ 0 := ne_of_gt hK₁
        have hne2 : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
        have hEq : K₁ * (2 : ℝ) ^ k * (1 / K₁ * (((2 : ℝ) ^ k)⁻¹ * N1)) = N1 := by
          field_simp [hne1, hne2]
        rwa [hEq] at this
      have hstep3 : K₂ * N1 ≤ K * (2 : ℝ) ^ k * ‖w2 hp k‖ := by
        calc K₂ * N1
            ≤ K₂ * (K₁ * (2 : ℝ) ^ k * ‖w2 hp k‖) := by gcongr
          _ = (K₁ * K₂) * (2 : ℝ) ^ k * ‖w2 hp k‖ := by ring
          _ ≤ K * (2 : ℝ) ^ k * ‖w2 hp k‖ := by gcongr
      calc (2 : ℝ) ^ (2 * k - 1)
          ≤ ‖w1 hp k‖ := norm_w1_ge hp hk1
        _ ≤ K * (2 : ℝ) ^ k * ‖w2 hp k‖ := hstep1.trans hstep3
        _ ≤ K * (2 : ℝ) ^ k * (2 * ((2 : ℝ) ^ (2 * k)) ^ (1 / p)) := by
            gcongr; exact norm_w2_le hp hk1
    have hpow_lhs : (2 : ℝ) ^ (2 * k - 1) = (1 / 2 : ℝ) * (2 : ℝ) ^ ((k : ℝ) * 2) := by
      rw [← hpow2k]
      have : 2 * k = (2 * k - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ]
      ring
    rw [hpow_lhs, hrpow_eq, hpowk] at hchain
    have hle : (2 : ℝ) ^ ((k : ℝ) * δ) ≤ 4 * K := by
      have hsplit : (2 : ℝ) ^ ((k : ℝ) * 2) =
          (2 : ℝ) ^ ((k : ℝ) * δ) * ((2 : ℝ) ^ (k : ℝ) * (2 : ℝ) ^ ((k : ℝ) * (2 / p))) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), hδ_eq]
        congr 1; ring
      rw [hsplit] at hchain
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (k : ℝ) * (2 : ℝ) ^ ((k : ℝ) * (2 / p)) := by positivity
      have hmul : (2 : ℝ) ^ ((k : ℝ) * δ) *
          ((2 : ℝ) ^ (k : ℝ) * (2 : ℝ) ^ ((k : ℝ) * (2 / p))) ≤
          (4 * K) * ((2 : ℝ) ^ (k : ℝ) * (2 : ℝ) ^ ((k : ℝ) * (2 / p))) := by
        linarith only [hchain]
      exact le_of_mul_le_mul_right hmul hpos
    exact not_lt_of_ge hle hk_gt

end FixedP

end MO209549Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_209549.main) := by
  rintro ⟨p, hfact, hp1, hp2, hprop⟩
  exact MO209549Proof.not_hasUniformIrredEquiv (p := p) hp1 hp2 hprop
