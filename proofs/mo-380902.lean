import OMAStatements.S_mo_380902

namespace OMA.S_mo_380902

open scoped BigOperators

private theorem eigenvalue_bound_of_quadratic_forms
    {V : Type*} [Fintype V] (degree : V → ℕ) (f : V → ℝ)
    (D : ℕ) (lam t : ℝ) (ht : 0 < t) (hf : f ≠ 0)
    (hD : ∀ i, degree i ≤ D)
    (hplus : 0 ≤ ∑ i, (t ^ 2 - t * lam + ((degree i : ℝ) - 1)) * f i ^ 2)
    (hminus : 0 ≤ ∑ i, (t ^ 2 + t * lam + ((degree i : ℝ) - 1)) * f i ^ 2) :
    |lam| ≤ t + ((D : ℝ) - 1) / t := by
  classical
  have hnorm : 0 < ∑ i, f i ^ 2 := by
    obtain ⟨i, hi⟩ : ∃ i, f i ≠ 0 := by
      by_contra! h
      exact hf (funext h)
    exact Finset.sum_pos' (fun j _ => sq_nonneg (f j))
      ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  have hbound (u : ℝ)
      (hu : 0 ≤ ∑ i, (t ^ 2 - t * u + ((degree i : ℝ) - 1)) * f i ^ 2) :
      u ≤ t + ((D : ℝ) - 1) / t := by
    have hs :
        (∑ i, (t ^ 2 - t * u + ((degree i : ℝ) - 1)) * f i ^ 2) ≤
        ∑ i, (t ^ 2 - t * u + ((D : ℝ) - 1)) * f i ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have hi : (degree i : ℝ) ≤ D := by exact_mod_cast hD i
      linarith
    have hp := hu.trans hs
    rw [← Finset.mul_sum] at hp
    have hc : 0 ≤ t ^ 2 - t * u + ((D : ℝ) - 1) :=
      nonneg_of_mul_nonneg_left hp hnorm
    have hu' : u - t ≤ ((D : ℝ) - 1) / t := (le_div_iff₀ ht).mpr (by linarith)
    linarith
  refine abs_le.mpr ⟨?_, hbound lam hplus⟩
  have hm := hbound (-lam) (by simpa only [mul_neg, sub_neg_eq_add] using hminus)
  linarith

private noncomputable def lifted {V : Type*} (G : SimpleGraph V) (t : ℝ) (f : V → ℝ) :
    Arc G → ℝ :=
  fun e => f e.val.2 - f e.val.1 / t

private theorem lifted_ne_zero
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℝ) (ht : 1 < |t|) (f : V → ℝ) (hf : f ≠ 0)
    (hkernel : ∀ i, (t ^ 2 + ((G.degree i : ℝ) - 1)) * f i =
      t * ((adjacency G).mulVec f) i) : lifted G t f ≠ 0 := by
  classical
  intro hz
  have ht0 : t ≠ 0 := by
    intro h
    rw [h, abs_zero] at ht
    linarith
  have ht2 : 0 < t ^ 2 - 1 := by
    have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
    nlinarith [sq_nonneg (|t| - 1)]
  have hadj (i j : V) (hij : G.Adj i j) : f i = 0 := by
    have h₁ : f j - f i / t = 0 := congrFun hz ⟨(i, j), hij⟩
    have h₂ : f i - f j / t = 0 := congrFun hz ⟨(j, i), hij.symm⟩
    have he₁ : f j * t = f i := by
      have he : f j = f i / t := sub_eq_zero.mp h₁
      exact (eq_div_iff ht0).mp he
    have he₂ : f i * t = f j := by
      have he : f i = f j / t := sub_eq_zero.mp h₂
      exact (eq_div_iff ht0).mp he
    have hprod : (t ^ 2 - 1) * f i = 0 := calc
      _ = (f i * t) * t - f i := by ring
      _ = 0 := by rw [he₂, he₁, sub_self]
    exact (mul_eq_zero.mp hprod).resolve_left (ne_of_gt ht2)
  apply hf
  funext i
  change f i = 0
  by_cases hi : ∃ j, G.Adj i j
  · obtain ⟨j, hj⟩ := hi
    exact hadj i j hj
  · have hrow : ((adjacency G).mulVec f) i = 0 := by
      simp [Matrix.mulVec, dotProduct, adjacency, not_exists.mp hi]
    have hdeg : G.degree i = 0 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      simpa only [SimpleGraph.mem_neighborFinset] using not_exists.mp hi
    have hzero := hkernel i
    simp only [hrow, hdeg, Nat.cast_zero, zero_sub, ← sub_eq_add_neg, mul_zero] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (ne_of_gt ht2)

/-- Sum a function over the arcs starting at a fixed vertex. -/
private theorem outgoing_sum
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    (j : V) (g : V → ℝ) :
    (∑ e : Arc G, if e.val.1 = j then g e.val.2 else 0) =
      ∑ k ∈ G.neighborFinset j, g k := by
  classical
  let e : { a : Arc G // a.val.1 = j } ≃ { k : V // G.Adj j k } :=
    { toFun := fun a => ⟨a.val.val.2, by simpa only [a.property] using a.val.property⟩
      invFun := fun k => ⟨⟨(j, k.val), k.property⟩, rfl⟩
      left_inv := by
        rintro ⟨⟨⟨a, b⟩, hab⟩, h⟩
        change a = j at h
        subst a
        rfl
      right_inv := fun _ => rfl }
  rw [← Finset.sum_filter]
  rw [Finset.sum_subtype (p := fun a : Arc G => a.val.1 = j) _ (fun a => by simp) (fun a : Arc G => g a.val.2)]
  rw [Finset.sum_subtype _ (G.mem_neighborFinset j) g]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

private theorem entry_mul_le_pow {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℕ) (a b c : I) (k l : ℕ) :
    (M ^ k) a b * (M ^ l) b c ≤ (M ^ (k + l)) a c := by
  rw [pow_add, Matrix.mul_apply]
  exact Finset.single_le_sum (f := fun x => (M ^ k) a x * (M ^ l) x c)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)

private theorem entry_le_trace_of_return {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℕ) (a b : I) (k l : ℕ) (h : 0 < (M ^ l) b a) :
    (M ^ k) a b ≤ Matrix.trace (M ^ (k + l)) := by
  calc
    _ ≤ (M ^ k) a b * (M ^ l) b a := by
      simpa using Nat.mul_le_mul_left ((M ^ k) a b) h
    _ ≤ (M ^ (k + l)) a a := entry_mul_le_pow M a b a k l
    _ ≤ Matrix.trace (M ^ (k + l)) :=
      Finset.single_le_sum (f := fun x => (M ^ (k + l)) x x)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)

/-- Choose a terminal reachability class among vertices with nonzero coordinates. -/
private theorem exists_return_root {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℕ) (u : I → ℝ) (hu : u ≠ 0) :
    ∃ a, u a ≠ 0 ∧ ∀ b, u b ≠ 0 → (∃ k : ℕ, 0 < (M ^ k) a b) →
      ∃ l : ℕ, 0 < (M ^ l) b a := by
  classical
  let s : Finset I := Finset.univ.filter (fun a => u a ≠ 0)
  let reach (a b : I) := ∃ k : ℕ, 0 < (M ^ k) a b
  let out (a : I) := s.filter (reach a)
  have hs : s.Nonempty := by
    obtain ⟨a, ha⟩ : ∃ a, u a ≠ 0 := by
      by_contra! h
      exact hu (funext h)
    exact ⟨a, by simpa [s] using ha⟩
  obtain ⟨a, ha, hmin⟩ := s.exists_min_image (fun a => (out a).card) hs
  refine ⟨a, by simpa [s] using ha, ?_⟩
  intro b hb hab
  have hsub : out b ⊆ out a := by
    intro c hc
    rcases Finset.mem_filter.mp hc with ⟨hc, l, hl⟩
    obtain ⟨k, hk⟩ := hab
    exact Finset.mem_filter.mpr ⟨hc, k + l,
      (Nat.mul_pos hk hl).trans_le (entry_mul_le_pow M a b c k l)⟩
  have hb' : b ∈ s := by simpa [s] using hb
  have he := Finset.eq_of_subset_of_card_le hsub (hmin b hb')
  have hself : a ∈ out a := Finset.mem_filter.mpr ⟨ha, 0, by simp⟩
  have haback : a ∈ out b := he.symm ▸ hself
  exact (Finset.mem_filter.mp haback).2

private theorem trace_growth_forbids_eigenvalue
    {I : Type*} [Fintype I] [DecidableEq I] (M : Matrix I I ℕ)
    (g r : ℝ) (hg : 0 < g) (hr : g < r)
    (hgrowth : ∀ᶠ k : ℕ in Filter.atTop, ((Matrix.trace (M ^ k) : ℕ) : ℝ) ≤ g ^ k)
    (u : I → ℝ) (hu : u ≠ 0)
    (hpow : ∀ k : ℕ, ((M ^ k).map (fun n : ℕ => (n : ℝ))).mulVec u = r ^ k • u) :
    False := by
  classical
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hgrowth
  obtain ⟨a, ha, hreturn⟩ := exists_return_root M u hu
  let returns (b : I) := ∃ l : ℕ, 0 < (M ^ l) b a
  let L (b : I) : ℕ := if h : returns b then Classical.choose h else 0
  have hterm (k : ℕ) (hk : K ≤ k) (b : I) :
      ((M ^ k) a b : ℝ) * |u b| ≤ g ^ k * (g ^ L b * |u b|) := by
    by_cases hb : u b = 0
    · simp [hb]
    by_cases hab : (M ^ k) a b = 0
    · simp only [hab, Nat.cast_zero, zero_mul]
      positivity
    have hret : returns b := hreturn b hb ⟨k, Nat.pos_of_ne_zero hab⟩
    have hl : 0 < (M ^ L b) b a := by
      dsimp only [L]
      rw [dif_pos hret]
      exact Classical.choose_spec hret
    have ht : ((M ^ k) a b : ℝ) ≤ ((Matrix.trace (M ^ (k + L b)) : ℕ) : ℝ) := by
      exact_mod_cast entry_le_trace_of_return M a b k (L b) hl
    have htr := ht.trans (hK (k + L b) (by omega))
    rw [pow_add] at htr
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right htr (abs_nonneg (u b))
  let C : ℝ := ∑ b, g ^ L b * |u b|
  have hratio (k : ℕ) (hk : K ≤ k) : (r / g) ^ k * |u a| ≤ C := by
    have he := congrFun (hpow k) a
    change (∑ b, ((M ^ k) a b : ℝ) * u b) = r ^ k * u a at he
    have hs : r ^ k * |u a| ≤ g ^ k * C := calc
      _ = |r ^ k * u a| := by rw [abs_mul, abs_of_nonneg (pow_nonneg (hg.le.trans hr.le) _)]
      _ = |∑ b, ((M ^ k) a b : ℝ) * u b| := by rw [he]
      _ ≤ ∑ b, ((M ^ k) a b : ℝ) * |u b| := by
        simpa only [abs_mul, Nat.abs_cast] using
          Finset.abs_sum_le_sum_abs (fun b => ((M ^ k) a b : ℝ) * u b) Finset.univ
      _ ≤ g ^ k * C := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun b _ => hterm k hk b)
    rw [div_pow, div_mul_eq_mul_div]
    exact (div_le_iff₀ (pow_pos hg _)).mpr (by simpa only [mul_comm] using hs)
  have hrg : 1 < r / g := (lt_div_iff₀ hg).mpr (by simpa using hr)
  have hlinear (n : ℕ) : 1 + (n : ℝ) * (r / g - 1) ≤ (r / g) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, pow_succ]
      have hb := mul_le_mul_of_nonneg_right ih (show 0 ≤ r / g by linarith)
      have hx := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (r / g - 1))
      linarith only [hb, hx]
  obtain ⟨k, hk⟩ := exists_nat_gt ((C / |u a|) / (r / g - 1))
  have hk' := (div_lt_iff₀ (sub_pos.mpr hrg)).mp hk
  have hk : C / |u a| < (r / g) ^ k := by linarith [hlinear k]
  have hlarge : C / |u a| < (r / g) ^ (max K k) :=
    hk.trans_le (pow_le_pow_right₀ hrg.le (le_max_right _ _))
  exact (not_lt_of_ge (hratio _ (le_max_left _ _)))
    ((div_lt_iff₀ (abs_pos.mpr ha)).mp hlarge)

private theorem lifted_eigenvector
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    (t : ℝ) (ht : t ≠ 0) (f : V → ℝ)
    (hkernel : ∀ i, (t ^ 2 + ((G.degree i : ℝ) - 1)) * f i =
      t * ((adjacency G).mulVec f) i) :
    ((transition G).map (fun n : ℕ => (n : ℝ))).mulVec (lifted G t f) =
      t • lifted G t f := by
  classical
  funext e
  let i := e.val.1
  let j := e.val.2
  let g (k : V) := if i ≠ k then f k - f j / t else 0
  change (∑ a : Arc G, ((transition G e a : ℕ) : ℝ) * lifted G t f a) =
    t * (f j - f i / t)
  have hsum : (∑ a : Arc G, ((transition G e a : ℕ) : ℝ) * lifted G t f a) =
      ∑ k ∈ G.neighborFinset j, g k := by
    rw [← outgoing_sum G j g]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h₁ : a.val.1 = j <;> by_cases h₂ : i = a.val.2 <;>
      simp [transition, lifted, g, i, j] at h₁ h₂ ⊢ <;>
      simp [h₁, h₂, eq_comm]
  rw [hsum]
  have hi : i ∈ G.neighborFinset j := (G.mem_neighborFinset j i).mpr e.property.symm
  have hall : ((adjacency G).mulVec f) j = ∑ k ∈ G.neighborFinset j, f k := by
    simp only [Matrix.mulVec, dotProduct, adjacency, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    congr 1
    ext k
    simp
  have hdrop : (∑ k ∈ G.neighborFinset j, g k) =
      (∑ k ∈ G.neighborFinset j, (f k - f j / t)) - (f i - f j / t) := by
    have eqsum : (∑ k ∈ G.neighborFinset j, g k) =
        ∑ k ∈ (G.neighborFinset j).erase i, (f k - f j / t) := by
      rw [← Finset.sum_erase_add _ _ hi]
      simp only [g, ne_self_iff_false, if_false, add_zero]
      refine Finset.sum_congr rfl ?_
      intro k hk
      simp [Ne.symm (Finset.ne_of_mem_erase hk)]
    rw [eqsum, ← Finset.sum_erase_add _ _ hi]
    ring
  rw [hdrop, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    G.card_neighborFinset_eq_degree, ← hall]
  field_simp
  linarith [hkernel j]

private theorem no_bethe_kernel
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    (γ : ℝ) (hγ : 0 ≤ γ)
    (hgrowth : ∀ᶠ k : ℕ in Filter.atTop, (geodesics G (2 * k) : ℝ) ≤ γ ^ (2 * k))
    (t : ℝ) (ht : max 1 γ < |t|) (f : V → ℝ)
    (hkernel : ∀ i, (t ^ 2 + ((G.degree i : ℝ) - 1)) * f i =
      t * ((adjacency G).mulVec f) i) : f = 0 := by
  classical
  by_contra hf
  have ht1 := (le_max_left 1 γ).trans_lt ht
  have htg := (le_max_right 1 γ).trans_lt ht
  have ht0 : t ≠ 0 := by intro eq; simp [eq] at ht1; linarith
  let g := ((γ + |t|) / 2) ^ 2
  have hg : 0 < g := by dsimp [g]; positivity
  have hgt : g < t ^ 2 := by
    dsimp only [g]
    rw [← sq_abs t]
    nlinarith [mul_pos (show 0 < |t| - (γ + |t|) / 2 by linarith)
      (show 0 < |t| + (γ + |t|) / 2 by linarith)]
  let u := lifted G t f
  have hu : u ≠ 0 := lifted_ne_zero G t ht1 f hf hkernel
  have he := lifted_eigenvector G t ht0 f hkernel
  let B : Matrix (Arc G) (Arc G) ℝ := (Nat.castRingHom ℝ).mapMatrix (transition G)
  have hB : B.mulVec u = t • u := he
  have hp (k : ℕ) : (B ^ k).mulVec u = t ^ k • u := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hB,
        smul_smul, pow_succ]
  refine trace_growth_forbids_eigenvalue (transition G ^ 2) g (t ^ 2) hg hgt ?_ u hu ?_
  · filter_upwards [hgrowth] with k hk
    rw [← pow_mul]
    refine hk.trans ?_
    dsimp only [g]
    rw [← pow_mul]
    exact pow_le_pow_left₀ hγ (by linarith) _
  · intro k
    change ((Nat.castRingHom ℝ).mapMatrix ((transition G ^ 2) ^ k)).mulVec u = _
    rw [map_pow, map_pow, ← pow_mul, ← pow_mul]
    exact hp _

private theorem nonnegative_of_no_kernel_on_interval
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : ℝ → Matrix V V ℝ) (cont : ∀ i j, Continuous fun t => H t i j)
    (a b : ℝ) (hab : a ≤ b)
    (hsymm : ∀ t ∈ Set.Icc a b, (H t).IsHermitian)
    (hker : ∀ t ∈ Set.Icc a b, ∀ v, (H t).mulVec v = 0 → v = 0)
    (hend : ∀ v : V → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (H b).mulVec v)
    (v : V → ℝ) : 0 ≤ v ⬝ᵥ (H a).mulVec v := by
  classical
  let q (x : ℝ × (V → ℝ)) := x.2 ⬝ᵥ (H x.1).mulVec x.2
  have hq : Continuous q := by
    unfold q dotProduct Matrix.mulVec
    exact continuous_finsetSum _ (fun i _ => (continuous_apply i |>.comp continuous_snd).mul
      (continuous_finsetSum _ (fun j _ =>
        ((cont i j).comp continuous_fst).mul ((continuous_apply j).comp continuous_snd))))
  have hsc (t c : ℝ) (x : V → ℝ) : q (t, c • x) = c ^ 2 * q (t, x) := by
    simp only [q, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  let S := Metric.sphere (0 : V → ℝ) 1
  have hnormalize (t : ℝ) {x : V → ℝ} (hx : x ≠ 0) :
      ∃ y ∈ S, q (t, y) = (‖x‖⁻¹) ^ 2 * q (t, x) := by
    refine ⟨‖x‖⁻¹ • x, ?_, hsc _ _ _⟩
    simp [S, norm_smul, norm_inv,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  let bad := (Set.Icc a b ×ˢ S) ∩ {x | q x ≤ 0}
  have hcompact : IsCompact bad :=
    (isCompact_Icc.prod (isCompact_sphere _ _)).inter_right (isClosed_le hq continuous_const)
  by_contra! hv
  have hv0 : v ≠ 0 := by intro eq; simp [eq] at hv
  obtain ⟨y, hy, hys⟩ := hnormalize a hv0
  have hne : bad.Nonempty := by
    refine ⟨(a, y), ⟨⟨⟨le_rfl, hab⟩, hy⟩, ?_⟩⟩
    change q (a, y) ≤ 0
    rw [hys]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hv.le
  obtain ⟨⟨s, z⟩, hmem, hmax⟩ := hcompact.exists_isMaxOn hne continuous_fst.continuousOn
  have hs : s ∈ Set.Icc a b := hmem.1.1
  have hz : z ≠ 0 := by
    have hzmem : z ∈ Metric.sphere (0 : V → ℝ) 1 := hmem.1.2
    intro eq
    simp [eq] at hzmem
  have hnonneg (x : V → ℝ) : 0 ≤ q (s, x) := by
    by_contra! hx
    have hx0 : x ≠ 0 := by intro eq; simp [q, eq] at hx
    obtain ⟨w, hw, hws⟩ := hnormalize s hx0
    have hw0 : w ≠ 0 := by
      change w ∈ Metric.sphere (0 : V → ℝ) 1 at hw
      intro eq
      simp [eq] at hw
    have hneg : q (s, w) < 0 := by
      rw [hws]
      exact mul_neg_of_pos_of_neg (pow_pos (inv_pos.mpr (norm_pos_iff.mpr hx0)) _) hx
    have hpos : 0 < q (b, w) := hend w hw0
    have hc : Continuous fun t => q (t, w) := hq.comp (continuous_id.prodMk continuous_const)
    obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc hs.2 hc.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (q (s, w)) (q (b, w)) from ⟨hneg.le, hpos.le⟩)
    have hts : s < t := by
      refine lt_of_le_of_ne ht.1 ?_
      intro eq
      rw [← eq] at hzero
      exact (ne_of_lt hneg) hzero
    have htbad : (t, w) ∈ bad := ⟨⟨⟨hs.1.trans ht.1, ht.2⟩, hw⟩, hzero.le⟩
    exact (not_le_of_gt hts) (hmax htbad)
  have hpositive : (H s).PosSemidef :=
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hsymm s hs) (fun x => by simpa using hnonneg x)
  have hzero : q (s, z) = 0 := le_antisymm hmem.2 (hnonneg z)
  have hzker : (H s).mulVec z = 0 := (hpositive.dotProduct_mulVec_zero_iff z).mp (by
    simpa [q] using hzero)
  exact hz (hker s hs z hzker)

private noncomputable def bethe {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℝ) : Matrix V V ℝ :=
  Matrix.diagonal (fun i => t ^ 2 + ((G.degree i : ℝ) - 1)) - t • adjacency G

private theorem bethe_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℝ) (x : V → ℝ) (i : V) :
    (bethe G t).mulVec x i = (t ^ 2 + ((G.degree i : ℝ) - 1)) * x i -
      t * (adjacency G).mulVec x i := by
  simp [bethe, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_diagonal]

private theorem adjacency_quadratic_bound {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    |x ⬝ᵥ (adjacency G).mulVec x| ≤ (Fintype.card V : ℝ) * ∑ i, x i ^ 2 := by
  classical
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  calc
    _ ≤ ∑ i, |∑ j, x i * (adjacency G i j * x j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, (x i ^ 2 + x j ^ 2) / 2 := by
      apply Finset.sum_le_sum
      intro i _
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
      intro j _
      by_cases h : G.Adj i j
      · simp only [adjacency, if_pos h, one_mul, abs_mul]
        nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
      · simp [adjacency, h]
        positivity
    _ = _ := by
      simp only [add_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ← Finset.sum_div]
      rw [← Finset.mul_sum, ← Finset.sum_div, ← Finset.mul_sum]
      ring

private theorem bethe_positive_large {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℝ)
    (ht : (Fintype.card V : ℝ) + 1 < |t|) (x : V → ℝ) (hx : x ≠ 0) :
    0 < x ⬝ᵥ (bethe G t).mulVec x := by
  classical
  let W : ℝ := ∑ i, x i ^ 2
  have hW : 0 < W := by
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! h
      exact hx (funext h)
    exact Finset.sum_pos' (fun j _ => sq_nonneg (x j))
      ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  have hquad : t * (x ⬝ᵥ (adjacency G).mulVec x) ≤ |t| * ((Fintype.card V : ℝ) * W) := by
    calc
      _ ≤ |t * (x ⬝ᵥ (adjacency G).mulVec x)| := le_abs_self _
      _ = |t| * |x ⬝ᵥ (adjacency G).mulVec x| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (adjacency_quadratic_bound G x) (abs_nonneg _)
  have hdiag : (t ^ 2 - 1) * W ≤ ∑ i, (t ^ 2 + ((G.degree i : ℝ) - 1)) * x i ^ 2 := by
    dsimp [W]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hdegree : (0 : ℝ) ≤ G.degree i := Nat.cast_nonneg _
    linarith
  have hform :
      x ⬝ᵥ (bethe G t).mulVec x =
        (∑ i, (t ^ 2 + ((G.degree i : ℝ) - 1)) * x i ^ 2) -
        t * (x ⬝ᵥ (adjacency G).mulVec x) := by
    simp only [dotProduct, bethe_apply, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl (fun i _ => by ring)
  have hc : 0 < t ^ 2 - 1 - |t| * (Fintype.card V : ℝ) := by
    have h1 : 1 < |t| := by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
    have hp := mul_pos (show 0 < |t| from by linarith)
      (show 0 < |t| - (Fintype.card V : ℝ) - 1 by linarith)
    nlinarith [sq_abs t]
  rw [hform]
  nlinarith only [hquad, hdiag, mul_pos hc hW]

private theorem bethe_signed_nonnegative {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (γ : ℝ) (hγ : 0 ≤ γ)
    (hgrowth : ∀ᶠ k : ℕ in Filter.atTop, (geodesics G (2 * k) : ℝ) ≤ γ ^ (2 * k))
    (t σ : ℝ) (ht : max 1 γ < t) (hσ : |σ| = 1) (x : V → ℝ) :
    0 ≤ x ⬝ᵥ (bethe G (σ * t)).mulVec x := by
  classical
  let T := max t ((Fintype.card V : ℝ) + 2)
  refine nonnegative_of_no_kernel_on_interval (fun s => bethe G (σ * s)) ?_ t T
    (le_max_left _ _) ?_ ?_ ?_ x
  · intro i j
    by_cases hij : i = j
    · subst j
      simp only [bethe, Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply]
      fun_prop
    · simp only [bethe, Matrix.sub_apply, Matrix.diagonal_apply_ne _ hij, Matrix.smul_apply]
      fun_prop
  · intro s hs
    ext i j
    by_cases hij : i = j
    · subst j
      simp [bethe]
    · simp [bethe, Matrix.diagonal_apply_ne, hij, Ne.symm hij, adjacency, G.adj_comm]
  · intro s hs v hv
    have hspos : 0 < s := (zero_lt_one.trans_le (le_max_left _ _)).trans
      (ht.trans_le hs.1)
    have hsabs : |σ * s| = s := by rw [abs_mul, hσ, one_mul, abs_of_pos hspos]
    apply no_bethe_kernel G γ hγ hgrowth _ (hsabs ▸ ht.trans_le hs.1) v
    intro i
    have hi := congrFun hv i
    rw [bethe_apply] at hi
    exact sub_eq_zero.mp hi
  · intro v hv
    have hT : (Fintype.card V : ℝ) + 1 < T :=
      (show (Fintype.card V : ℝ) + 1 < (Fintype.card V : ℝ) + 2 by linarith).trans_le
        (le_max_right _ _)
    have hTpos : 0 < T := by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
    apply bethe_positive_large G _ _ v hv
    rwa [abs_mul, hσ, one_mul, abs_of_pos hTpos]

theorem solve : type_of% @main := by
  intro V G _ _ _ D γ hγ hD hgrowth lam f hf he t ht
  have htpos : 0 < t := (zero_lt_one.trans_le (le_max_left _ _)).trans ht
  have hpositive := bethe_signed_nonnegative G γ hγ hgrowth t 1 ht (abs_one) f
  have hnegative := bethe_signed_nonnegative G γ hγ hgrowth t (-1) ht (by norm_num) f
  have hcalc (s : ℝ) : f ⬝ᵥ (bethe G s).mulVec f =
      ∑ i, (s ^ 2 - s * lam + ((G.degree i : ℝ) - 1)) * f i ^ 2 := by
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro i _
    rw [bethe_apply, he]
    change f i * ((s ^ 2 + ((G.degree i : ℝ) - 1)) * f i - s * (lam * f i)) = _
    ring
  refine eigenvalue_bound_of_quadratic_forms (fun i => G.degree i) f D lam t htpos hf hD ?_ ?_
  · simpa only [one_mul, hcalc] using hpositive
  · simpa only [neg_one_mul, hcalc, neg_sq, neg_mul, sub_neg_eq_add, one_mul] using hnegative

end OMA.S_mo_380902

theorem OMA.solution : type_of% @OMA.S_mo_380902.main := OMA.S_mo_380902.solve
