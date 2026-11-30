import OMAStatements.S_arxiv_2504_04778

noncomputable section

namespace OMA.S_arxiv_2504_04778

open Function Set Filter
open scoped Topology

namespace Rotation

def θ : ℝ := 2 * Real.pi * Real.sqrt 2
def ω : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

lemma unit_ω : ‖ω‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

lemma not_root (n : ℕ) (hn : n > 0) : ω ^ n ≠ 1 := by
  intro h
  rw [ω, ← Complex.exp_nat_mul] at h
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
  have he := congrArg Complex.im hk
  have hcancel : (n : ℝ) * θ = (k : ℝ) * (2 * Real.pi) := by
    simpa [mul_assoc, Complex.mul_im, Complex.mul_re] using he
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hπ : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  have hnroot : (n : ℝ) * Real.sqrt 2 = (k : ℝ) := by
    apply mul_right_cancel₀ hπ
    simpa [θ, mul_assoc, mul_left_comm, mul_comm] using hcancel
  apply irrational_sqrt_two.ne_rational k (n : ℤ)
  have heq := (eq_div_iff hn0).2 (by linarith : Real.sqrt 2 * (n : ℝ) = (k : ℝ))
  simpa using heq

def L : Phase →ₗ[ℝ] Phase where
  toFun p := (ω * p.1, -p.2)
  map_add' p q := by ext <;> simp [mul_add, add_comm]
  map_smul' c p := by
    ext
    · simp [Complex.real_smul]; ring
    · simp

lemma L_apply (p : Phase) : L p = (ω * p.1, -p.2) := rfl

def R (p : Phase) : Phase := L p

lemma R_iso : Isometry R := by
  intro p q
  rw [edist_dist, edist_dist]
  congr 1
  rw [Prod.dist_eq, Prod.dist_eq]
  simp only [R, L_apply, dist_eq_norm, ← mul_sub, norm_mul, unit_ω, one_mul, neg_sub_neg]
  rw [norm_sub_rev q.2 p.2]

def T (p : Phase) : Phase :=
  if |p.2| < 1 / 2 then (1 / 2 : ℝ) • p else R p

def start : Phase := (1,1)
def orbit (n : ℕ) : Phase := (T^[n]) start
def A : Set Phase := Omega T start
def K : Set Phase := {p | ‖p.1‖ = 1 ∧ |p.2| = 1}

lemma closed_K : IsClosed K :=
  (isClosed_eq continuous_fst.norm continuous_const).inter
    (isClosed_eq continuous_snd.abs continuous_const)

lemma K_bound : K ⊆ Metric.closedBall (0 : Phase) 1 := by
  rintro p ⟨h1,h2⟩
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, h1, Real.norm_eq_abs, h2]
  norm_num

lemma on_K {p : Phase} (hp : p ∈ K) : T p = R p := by
  rw [T, hp.2, if_neg (by norm_num)]

lemma R_preserves : MapsTo R K K := by
  rintro p ⟨h1,h2⟩
  change ‖ω * p.1‖ = 1 ∧ |-p.2| = 1
  simp [unit_ω, h1, h2]

lemma T_preserves : MapsTo T K K := fun _ hp => on_K hp ▸ R_preserves hp

lemma orbit_succ (n : ℕ) : orbit (n + 1) = T (orbit n) := by
  simp [orbit, Function.iterate_succ_apply']

lemma orbit_K (n : ℕ) : orbit n ∈ K := by
  induction n with
  | zero => simp [orbit, start, K]
  | succ n ih => rw [orbit_succ]; exact T_preserves ih

lemma A_K : A ⊆ K := by
  intro p hp
  apply closure_minimal (range_subset_iff.mpr orbit_K) closed_K
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨n, _, hn⟩ := hp ε hε 0
  exact ⟨orbit n, mem_range_self n, by rwa [dist_comm]⟩

lemma A_bounded : Bornology.IsBounded A :=
  Metric.isBounded_closedBall.subset (A_K.trans K_bound)

lemma seq_omega {p : Phase} {f : ℕ → ℕ} (hf : ∀ n, n ≤ f n)
    (ht : Tendsto (orbit ∘ f) atTop (𝓝 p)) : p ∈ A := by
  intro ε hε N
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp ht ε hε
  exact ⟨f (max M N), (le_max_right _ _).trans (hf _), hM _ (le_max_left _ _)⟩

lemma omega_seq {p : Phase} (hp : p ∈ A) :
    ∃ f : ℕ → ℕ, (∀ n, n + 1 ≤ f n) ∧ Tendsto (orbit ∘ f) atTop (𝓝 p) := by
  let u (n : ℕ) : ℝ := (1 / 2) ^ n
  have hu : Tendsto u atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hex (n : ℕ) := hp (u n) (by unfold u; positivity) (n + 1)
  choose f hf hdist using hex
  refine ⟨f, hf, Metric.tendsto_atTop.mpr ?_⟩
  intro ε hε
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 hu).2 _ hε)
  exact ⟨M, fun n hn => (hdist n).trans (hM n hn)⟩

lemma A_nonempty : A.Nonempty := by
  obtain ⟨p, _, f, hf, hlim⟩ := tendsto_subseq_of_bounded
    Metric.isBounded_closedBall (x := orbit) fun n => K_bound (orbit_K n)
  exact ⟨p, seq_omega hf.id_le hlim⟩

lemma invariant : T '' A = A := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨f, hf, hlim⟩ := omega_seq hq
    apply seq_omega (f := fun n => f n + 1) (fun n => by have := hf n; omega)
    have ht := R_iso.continuous.continuousAt.tendsto.comp hlim
    rw [← on_K (A_K hq)] at ht
    convert ht using 1
    funext n
    exact (orbit_succ (f n)).trans (on_K (orbit_K (f n)))
  · intro hp
    obtain ⟨f, hf, hlim⟩ := omega_seq hp
    let g (n : ℕ) := f n - 1
    have hg (n : ℕ) : n ≤ g n := by have := hf n; unfold g; omega
    obtain ⟨q, _, k, hk, hklim⟩ := tendsto_subseq_of_bounded
      Metric.isBounded_closedBall (x := orbit ∘ g) fun n => K_bound (orbit_K (g n))
    have hqω := seq_omega (f := g ∘ k) (fun n => (hk.id_le n).trans (hg (k n))) hklim
    refine ⟨q, hqω, ?_⟩
    rw [on_K (A_K hqω)]
    apply tendsto_nhds_unique (l := (atTop : Filter ℕ)) (f := (orbit ∘ f) ∘ k)
    · have ht := R_iso.continuous.continuousAt.tendsto.comp hklim
      convert ht using 1
      funext n
      have hs : f (k n) = g (k n) + 1 := by have := hf (k n); unfold g; omega
      change orbit (f (k n)) = R (orbit (g (k n)))
      rw [hs, orbit_succ, on_K (orbit_K _)]
    · exact hlim.comp hk.tendsto_atTop

lemma iter_K (p : Phase) (hp : p ∈ K) (n : ℕ) : (T^[n]) p = (R^[n]) p ∧ (T^[n]) p ∈ K := by
  induction n with
  | zero => simpa using hp
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact ⟨(on_K ih.2).trans (congrArg R ih.1), T_preserves ih.2⟩

lemma iter_re (p : Phase) (n : ℕ) : ((R^[n]) p).1 = ω ^ n * p.1 := by
  induction n with
  | zero => simp
  | succ n ih => simp [Function.iterate_succ_apply', R, L_apply, ih, pow_succ', mul_assoc]

lemma no_periodic {p : Phase} (hp : p ∈ K) (n : ℕ) (hn : 0 < n) : (T^[n]) p ≠ p := by
  intro h
  have h1 := congrArg Prod.fst ((iter_K p hp n).1.symm.trans h)
  rw [iter_re] at h1
  apply not_root n hn
  have hp0 : p.1 ≠ 0 := fun he => by
    have hh := hp.1
    rw [he, norm_zero] at hh
    exact zero_ne_one hh
  exact mul_right_cancel₀ hp0 (by simpa using h1)

lemma no_dense : ¬ DenseCycles T A := by
  have he : {p ∈ A | ∃ k > 0, (T^[k]) p = p} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro p ⟨hp, k, hk, he⟩
    exact no_periodic (A_K hp) k hk he
  intro h
  obtain ⟨p, hp⟩ := A_nonempty
  have hc := h hp
  rw [he, closure_empty] at hc
  exact hc

lemma rotate_iterate_isometry (k : ℕ) : Isometry (R^[k]) := by
  induction k with
  | zero => exact isometry_id
  | succ k ih =>
    rw [Function.iterate_succ']
    exact R_iso.comp ih

lemma no_sensitive : ¬ Sensitive T A := by
  rintro ⟨δ, hδ, hs⟩
  obtain ⟨p, hp⟩ := A_nonempty
  obtain ⟨q, hq, hqp, k, hk⟩ := hs p hp δ hδ
  rw [(iter_K q (A_K hq) k).1, (iter_K p (A_K hp) k).1] at hk
  have he : dist ((R^[k]) q) ((R^[k]) p) = dist q p := (rotate_iterate_isometry k).dist_eq q p
  rw [he] at hk
  exact (not_le_of_gt hqp) hk

lemma zero_not_A : (0 : Phase) ∉ A := by
  intro h
  have hp := (A_K h).1
  norm_num at hp

lemma T_sink : HyperbolicSink T := by
  refine ⟨1 / 2, by norm_num, 1 / 2, by norm_num, fun p hp => ?_⟩
  rw [T, if_pos]
  rw [Prod.norm_def, Real.norm_eq_abs] at hp
  exact (le_max_right _ _).trans_lt hp

lemma discontinuous : ¬ Continuous T := by
  intro h
  let p : Phase := (0, 1/2)
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuous_iff.mp h p (1/4) (by norm_num)
  let t : ℝ := min (δ/2) (1/4)
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  have htδ : t < δ := (min_le_left _ _).trans_lt (by linarith)
  have htq : t ≤ 1/4 := min_le_right _ _
  let q : Phase := (0, 1/2 - t)
  have hqp : dist q p < δ := by
    simpa [q, p, Prod.dist_eq, dist_eq_norm, Real.norm_eq_abs, abs_of_pos ht, abs_of_nonneg ht.le, hδ] using htδ
  have hqz : |q.2| < 1/2 := by
    change |(1/2 : ℝ) - t| < 1/2
    rw [abs_lt]
    constructor <;> linarith
  have hTp : (T p).2 = -(1/2) := by norm_num [T, R, L_apply, p]
  have hTq : (T q).2 = (1/2) * (1/2 - t) := by rw [T, if_pos hqz]; rfl
  have hc := (le_max_right (dist (T q).1 (T p).1) _).trans_lt (hclose q hqp)
  rw [dist_eq_norm, Real.norm_eq_abs, hTp, hTq, abs_lt] at hc
  linarith [hc.2]

lemma T_admissible : Admissible T := by
  refine ⟨⟨2, ![(1/2 : ℝ) • LinearMap.id, L], ?_, ?_⟩, discontinuous⟩
  · intro i p
    constructor
    · intro h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      fin_cases i
      · change (1/2 : ℝ) • p.1 = p.1 at h1
        change (1/2 : ℝ) * p.2 = p.2 at h2
        have hhalf : (1/2 : ℂ) * p.1 = p.1 := by simpa [Complex.real_smul] using h1
        apply Prod.ext
        · change p.1 = 0
          linear_combination -2 * hhalf
        · change p.2 = 0
          linarith
      · change ω * p.1 = p.1 at h1
        change -p.2 = p.2 at h2
        have hz : p.1 = 0 := by
          by_contra hn
          exact not_root 1 (by omega) (by
            simpa using mul_right_cancel₀ hn (show ω * p.1 = 1 * p.1 by simpa using h1))
        apply Prod.ext hz
        change p.2 = 0
        linarith
    · rintro rfl
      exact LinearMap.map_zero _
  · intro p
    unfold T
    split
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

end Rotation

end OMA.S_arxiv_2504_04778

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_04778.main := by
  open OMA.S_arxiv_2504_04778.Rotation in
  exact ⟨T, start, T_admissible, T_sink, A_bounded, zero_not_A, invariant, no_dense, no_sensitive⟩
