import OMAStatements.S_mo_273710
import Mathlib

open scoped ENNReal
open Filter Topology

namespace OMA.P_mo_273710

/-! The adjacency operator of the rooted binary tree (vertex `m` has children `2m+1`, `2m+2`)
is real, symmetric and bounded on every `ℓ^p`, and on `ℓ^∞` it has the eigenvalue `i`. -/

def s1 (n : ℕ) : ℕ := 2 * n + 1
def s2 (n : ℕ) : ℕ := 2 * n + 2

def P1 (g : ℕ → ℂ) (m : ℕ) : ℂ := if m % 2 = 1 then g (m / 2) else 0
def P2 (g : ℕ → ℂ) (m : ℕ) : ℂ := if m % 2 = 0 ∧ m ≠ 0 then g (m / 2 - 1) else 0

def A (g : ℕ → ℂ) (m : ℕ) : ℂ := g (s1 m) + g (s2 m) + P1 g m + P2 g m

theorem s1_inj : Function.Injective s1 := fun a b h => by simp only [s1] at h; omega
theorem s2_inj : Function.Injective s2 := fun a b h => by simp only [s2] at h; omega

theorem P1_s1 (g : ℕ → ℂ) (n : ℕ) : P1 g (s1 n) = g n := by
  unfold P1
  split_ifs with h
  · congr 1; simp only [s1]; omega
  · exfalso; simp only [s1] at h; omega

theorem P1_off (g : ℕ → ℂ) (m : ℕ) (hm : m ∉ Set.range s1) : P1 g m = 0 := by
  unfold P1
  split_ifs with h
  · exact absurd ⟨m / 2, by simp only [s1]; omega⟩ hm
  · rfl

theorem P2_s2 (g : ℕ → ℂ) (n : ℕ) : P2 g (s2 n) = g n := by
  unfold P2
  split_ifs with h
  · congr 1; simp only [s2]; omega
  · exfalso; simp only [s2] at h; omega

theorem P2_off (g : ℕ → ℂ) (m : ℕ) (hm : m ∉ Set.range s2) : P2 g m = 0 := by
  unfold P2
  split_ifs with h
  · exact absurd ⟨m / 2 - 1, by simp only [s2]; omega⟩ hm
  · rfl

theorem toReal_pos_of {p : ℝ≥0∞} (hp : 1 ≤ p) (hpi : p ≠ ∞) : 0 < p.toReal :=
  ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hp).ne' hpi

theorem memℓp_comp {σ : ℕ → ℕ} (hσ : Function.Injective σ) {g : ℕ → ℂ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hg : Memℓp g p) : Memℓp (fun n => g (σ n)) p := by
  rcases eq_or_ne p ∞ with rfl | hpi
  · rw [memℓp_infty_iff] at hg ⊢
    obtain ⟨C, hC⟩ := hg
    exact ⟨C, by rintro _ ⟨n, rfl⟩; exact hC ⟨σ n, rfl⟩⟩
  · have hp0 := toReal_pos_of hp hpi
    rw [memℓp_gen_iff hp0] at hg ⊢
    exact hg.comp_injective hσ

theorem memℓp_push {σ : ℕ → ℕ} (hσ : Function.Injective σ) {g h : ℕ → ℂ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (h0 : ∀ m ∉ Set.range σ, h m = 0) (h1 : ∀ n, h (σ n) = g n)
    (hg : Memℓp g p) : Memℓp h p := by
  rcases eq_or_ne p ∞ with rfl | hpi
  · rw [memℓp_infty_iff] at hg ⊢
    obtain ⟨C, hC⟩ := hg
    have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC ⟨0, rfl⟩)
    refine ⟨C, ?_⟩
    rintro _ ⟨m, rfl⟩
    by_cases hm : m ∈ Set.range σ
    · obtain ⟨n, rfl⟩ := hm
      simp only [h1]
      exact hC ⟨n, rfl⟩
    · simp only [h0 m hm, norm_zero]
      exact hC0
  · have hp0 := toReal_pos_of hp hpi
    rw [memℓp_gen_iff hp0] at hg ⊢
    refine (hσ.summable_iff (f := fun m => ‖h m‖ ^ p.toReal) ?_).1 ?_
    · intro m hm
      simp only [h0 m hm, norm_zero]
      exact Real.zero_rpow hp0.ne'
    · simpa only [Function.comp_def, h1] using hg

theorem memA {g : ℕ → ℂ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hg : Memℓp g p) : Memℓp (A g) p := by
  have a1 := memℓp_comp s1_inj hp hg
  have a2 := memℓp_comp s2_inj hp hg
  have a3 := memℓp_push s1_inj hp (P1_off g) (P1_s1 g) hg
  have a4 := memℓp_push s2_inj hp (P2_off g) (P2_s2 g) hg
  have e : A g = (fun n => g (s1 n)) + (fun n => g (s2 n)) + P1 g + P2 g := by
    funext m
    simp only [A, Pi.add_apply]
  rw [e]
  exact ((a1.add a2).add a3).add a4

section ops

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

noncomputable def Alin : lp (fun _ : ℕ => ℂ) p →ₗ[ℂ] lp (fun _ : ℕ => ℂ) p where
  toFun f := ⟨A f, memA (Fact.out) f.2⟩
  map_add' f g := by
    apply lp.ext
    funext m
    show A (⇑(f + g)) m = A ⇑f m + A ⇑g m
    rw [lp.coeFn_add]
    simp only [A, P1, P2, Pi.add_apply]
    split_ifs <;> ring
  map_smul' c f := by
    apply lp.ext
    funext m
    show A (⇑(c • f)) m = c * A ⇑f m
    rw [lp.coeFn_smul]
    simp only [A, P1, P2, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring

theorem coord_tendsto {u : ℕ → lp (fun _ : ℕ => ℂ) p} {x : lp (fun _ : ℕ => ℂ) p}
    (hu : Tendsto u atTop (𝓝 x)) (i : ℕ) :
    Tendsto (fun k => (u k : ℕ → ℂ) i) atTop (𝓝 ((x : ℕ → ℂ) i)) := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)).ne'
  rw [tendsto_iff_norm_sub_tendsto_zero] at hu ⊢
  refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hu
  have := lp.norm_apply_le_norm hp0 (u k - x) i
  simpa [lp.coeFn_sub] using this

noncomputable def Acl : lp (fun _ : ℕ => ℂ) p →L[ℂ] lp (fun _ : ℕ => ℂ) p :=
  ContinuousLinearMap.ofSeqClosedGraph (g := Alin p) (by
    intro u x y hu hy
    apply lp.ext
    funext m
    have h1 := coord_tendsto p hy m
    have h2 : Tendsto (fun k => A (u k) m) atTop (𝓝 (A x m)) := by
      have c := coord_tendsto p hu
      simp only [A, P1, P2]
      refine (((c _).add (c _)).add ?_).add ?_ <;> split_ifs <;>
        first | exact c _ | exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2)

theorem Acl_apply (f : lp (fun _ : ℕ => ℂ) p) : ((Acl p f : lp (fun _ : ℕ => ℂ) p) : ℕ → ℂ) = A f :=
  rfl

end ops

theorem summable_mul_conj {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpi : p ≠ ∞) (hpq : p⁻¹ + q⁻¹ = 1)
    {F G : ℕ → ℂ} (hF : Memℓp F p) (hG : Memℓp G q) : Summable (fun n => F n * G n) := by
  rcases eq_or_lt_of_le hp with h1 | h1
  · subst h1
    have hq : q⁻¹ = 0 := by
      by_contra hne
      have := ENNReal.lt_add_right ENNReal.one_ne_top hne
      rw [inv_one] at hpq
      rw [hpq] at this
      exact lt_irrefl _ this
    have hq' : q = ∞ := ENNReal.inv_eq_zero.1 hq
    subst hq'
    rw [memℓp_infty_iff] at hG
    obtain ⟨C, hC⟩ := hG
    have hF1 : Summable (fun n => ‖F n‖) := by
      have := (memℓp_gen_iff (by norm_num : 0 < (1:ℝ≥0∞).toReal)).1 hF
      simpa using this
    refine Summable.of_norm_bounded (hF1.mul_left C) (fun n => ?_)
    rw [norm_mul]
    have := hC ⟨n, rfl⟩
    calc ‖F n‖ * ‖G n‖ ≤ ‖F n‖ * C := mul_le_mul_of_nonneg_left this (norm_nonneg _)
      _ = C * ‖F n‖ := mul_comm _ _
  · have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
    have hq0 : q ≠ 0 := by
      intro h
      rw [h, ENNReal.inv_zero] at hpq
      simp at hpq
    have hqi : q ≠ ∞ := by
      intro h
      rw [h, ENNReal.inv_top, add_zero, ENNReal.inv_eq_one] at hpq
      exact h1.ne' hpq
    have hreal : p.toReal⁻¹ + q.toReal⁻¹ = 1 := by
      have := congrArg ENNReal.toReal hpq
      rwa [ENNReal.toReal_add (ENNReal.inv_ne_top.2 hp0) (ENNReal.inv_ne_top.2 hq0),
        ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_one] at this
    have hpq' : p.toReal.HolderConjugate q.toReal :=
      ⟨by rw [inv_one]; exact hreal, ENNReal.toReal_pos hp0 hpi, ENNReal.toReal_pos hq0 hqi⟩
    have := lp.summable_mul hpq' (⟨F, hF⟩ : lp (fun _ : ℕ => ℂ) p)
      (⟨G, hG⟩ : lp (fun _ : ℕ => ℂ) q)
    refine Summable.of_norm ?_
    simpa [norm_mul] using this

theorem reindex1 (f g : ℕ → ℂ) : ∑' n, f (s1 n) * g n = ∑' m, f m * P1 g m := by
  have := s1_inj.tsum_eq (f := fun m => f m * P1 g m) (by
    intro m hm
    by_contra hr
    apply hm
    simp only [P1_off g m hr, mul_zero])
  simpa only [P1_s1] using this

theorem reindex2 (f g : ℕ → ℂ) : ∑' n, f (s2 n) * g n = ∑' m, f m * P2 g m := by
  have := s2_inj.tsum_eq (f := fun m => f m * P2 g m) (by
    intro m hm
    by_contra hr
    apply hm
    simp only [P2_off g m hr, mul_zero])
  simpa only [P2_s2] using this

theorem reindex1' (f g : ℕ → ℂ) : ∑' n, P1 f n * g n = ∑' m, f m * g (s1 m) := by
  have := s1_inj.tsum_eq (f := fun n => P1 f n * g n) (by
    intro m hm
    by_contra hr
    apply hm
    simp only [P1_off f m hr, zero_mul])
  simpa only [P1_s1] using this.symm

theorem reindex2' (f g : ℕ → ℂ) : ∑' n, P2 f n * g n = ∑' m, f m * g (s2 m) := by
  have := s2_inj.tsum_eq (f := fun n => P2 f n * g n) (by
    intro m hm
    by_contra hr
    apply hm
    simp only [P2_off f m hr, zero_mul])
  simpa only [P2_s2] using this.symm

theorem pair {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpi : p ≠ ∞) (hpq : p⁻¹ + q⁻¹ = 1)
    (f g : ℕ → ℂ) (hf : Memℓp f p) (hg : Memℓp g q) :
    ∑' n, A f n * g n = ∑' n, f n * A g n := by
  have hq : 1 ≤ q := by
    have : q⁻¹ ≤ 1 := by rw [← hpq]; exact le_add_self
    exact ENNReal.inv_le_one.1 this
  have Sm := fun {F G : ℕ → ℂ} (hF : Memℓp F p) (hG : Memℓp G q) =>
    summable_mul_conj hp hpi hpq hF hG
  have f1 := memℓp_comp s1_inj hp hf
  have f2 := memℓp_comp s2_inj hp hf
  have f3 := memℓp_push s1_inj hp (P1_off f) (P1_s1 f) hf
  have f4 := memℓp_push s2_inj hp (P2_off f) (P2_s2 f) hf
  have g1 := memℓp_comp s1_inj hq hg
  have g2 := memℓp_comp s2_inj hq hg
  have g3 := memℓp_push s1_inj hq (P1_off g) (P1_s1 g) hg
  have g4 := memℓp_push s2_inj hq (P2_off g) (P2_s2 g) hg
  have eL : ∑' n, A f n * g n = ∑' n, f (s1 n) * g n + ∑' n, f (s2 n) * g n +
      ∑' n, P1 f n * g n + ∑' n, P2 f n * g n := by
    rw [← (Sm f1 hg).tsum_add (Sm f2 hg), ← ((Sm f1 hg).add (Sm f2 hg)).tsum_add (Sm f3 hg),
      ← (((Sm f1 hg).add (Sm f2 hg)).add (Sm f3 hg)).tsum_add (Sm f4 hg)]
    congr 1
    funext n
    simp only [A]
    ring
  have eR : ∑' n, f n * A g n = ∑' n, f n * g (s1 n) + ∑' n, f n * g (s2 n) +
      ∑' n, f n * P1 g n + ∑' n, f n * P2 g n := by
    rw [← (Sm hf g1).tsum_add (Sm hf g2), ← ((Sm hf g1).add (Sm hf g2)).tsum_add (Sm hf g3),
      ← (((Sm hf g1).add (Sm hf g2)).add (Sm hf g3)).tsum_add (Sm hf g4)]
    congr 1
    funext n
    simp only [A]
    ring
  rw [eL, eR, reindex1, reindex2, reindex1', reindex2']
  ring

theorem conjA (f g : ℕ → ℂ) (h : ∀ n, g n = starRingEnd ℂ (f n)) (n : ℕ) :
    A g n = starRingEnd ℂ (A f n) := by
  simp only [A, P1, P2, h]
  split_ifs <;> simp [map_add]

/-- The bounded eigenfunction: a radial function on the tree. -/
noncomputable def psi (l : ℕ) : ℂ := Complex.I ^ (l + 1) - (-Complex.I / 2) ^ (l + 1)

noncomputable def phi (m : ℕ) : ℂ := psi (Nat.log 2 (m + 1))

theorem psi_rec (l : ℕ) : psi (l + 1 + 1) + psi (l + 1 + 1) + psi l = Complex.I * psi (l + 1) := by
  simp only [psi]
  linear_combination (Complex.I ^ (l + 1) - (-Complex.I / 2) ^ (l + 1)) * Complex.I_sq

theorem psi_root : psi (0 + 1) + psi (0 + 1) = Complex.I * psi 0 := by
  simp only [psi]
  ring

theorem psi_bound (l : ℕ) : ‖psi l‖ ≤ 2 := by
  simp only [psi]
  have h1 : ‖Complex.I ^ (l + 1)‖ = 1 := by rw [norm_pow, Complex.norm_I, one_pow]
  have h2 : ‖(-Complex.I / 2) ^ (l + 1)‖ ≤ 1 := by
    rw [norm_pow, norm_div, norm_neg, Complex.norm_I]
    apply pow_le_one₀ (by positivity)
    norm_num
  calc ‖Complex.I ^ (l + 1) - (-Complex.I / 2) ^ (l + 1)‖
      ≤ ‖Complex.I ^ (l + 1)‖ + ‖(-Complex.I / 2) ^ (l + 1)‖ := norm_sub_le _ _
    _ ≤ 2 := by linarith

theorem lev1 (m : ℕ) : Nat.log 2 (s1 m + 1) = Nat.log 2 (m + 1) + 1 := by
  rw [Nat.log_of_one_lt_of_le (by norm_num) (by simp only [s1]; omega)]
  congr 2
  simp only [s1]
  omega

theorem lev2 (m : ℕ) : Nat.log 2 (s2 m + 1) = Nat.log 2 (m + 1) + 1 := by
  rw [Nat.log_of_one_lt_of_le (by norm_num) (by simp only [s2]; omega)]
  congr 2
  simp only [s2]
  omega

theorem phi_s1 (k : ℕ) : phi (s1 k) = psi (Nat.log 2 (k + 1) + 1) := by
  simp only [phi]; rw [lev1]

theorem phi_s2 (k : ℕ) : phi (s2 k) = psi (Nat.log 2 (k + 1) + 1) := by
  simp only [phi]; rw [lev2]

theorem eigen (m : ℕ) : A phi m = Complex.I * phi m := by
  rcases (by omega : m = 0 ∨ m % 2 = 1 ∨ (m % 2 = 0 ∧ m ≠ 0)) with h | h | h
  · subst h
    have e1 : P1 phi 0 = 0 := P1_off phi 0 (by rintro ⟨n, hn⟩; simp only [s1] at hn; omega)
    have e2 : P2 phi 0 = 0 := P2_off phi 0 (by rintro ⟨n, hn⟩; simp only [s2] at hn; omega)
    simp only [A, e1, e2, phi_s1, phi_s2]
    have e0 : phi 0 = psi 0 := by simp [phi]
    rw [e0, Nat.zero_add, Nat.log_one_right, add_zero, add_zero]
    exact psi_root
  · obtain ⟨n, rfl⟩ : ∃ n, m = s1 n := ⟨m / 2, by simp only [s1]; omega⟩
    have e2 : P2 phi (s1 n) = 0 :=
      P2_off phi _ (by rintro ⟨k, hk⟩; simp only [s1, s2] at hk; omega)
    simp only [A, e2, phi_s1, phi_s2, P1_s1, add_zero]
    rw [lev1]
    simp only [phi]
    linear_combination psi_rec (Nat.log 2 (n + 1))
  · obtain ⟨n, rfl⟩ : ∃ n, m = s2 n := ⟨m / 2 - 1, by simp only [s2]; omega⟩
    have e1 : P1 phi (s2 n) = 0 :=
      P1_off phi _ (by rintro ⟨k, hk⟩; simp only [s1, s2] at hk; omega)
    simp only [A, e1, phi_s1, phi_s2, P2_s2, add_zero]
    rw [lev2]
    simp only [phi]
    linear_combination psi_rec (Nat.log 2 (n + 1))

theorem phi_mem : Memℓp phi ∞ := by
  rw [memℓp_infty_iff]
  exact ⟨2, by rintro _ ⟨m, rfl⟩; exact psi_bound _⟩

end OMA.P_mo_273710

open OMA.P_mo_273710 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_273710.main) := by
  intro h
  have hS1 : ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f : lp (fun _ : ℕ => ℂ) ∞,
      Memℓp (f : ℕ → ℂ) p → Memℓp (Acl ∞ f : ℕ → ℂ) p := fun p hp f hf => memA hp hf
  have hS2 : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)],
      ∃ T : lp (fun _ : ℕ => ℂ) p →L[ℂ] lp (fun _ : ℕ => ℂ) p,
        ∀ (f : lp (fun _ : ℕ => ℂ) p) (g : lp (fun _ : ℕ => ℂ) ∞),
          (∀ n, g n = f n) → ∀ n, T f n = Acl ∞ g n := by
    intro p _
    refine ⟨Acl p, fun f g hfg n => ?_⟩
    have e : (g : ℕ → ℂ) = f := funext hfg
    show A f n = A g n
    rw [e]
  have hS3 : ∀ p q : ℝ≥0∞, 1 ≤ p → p ≠ ∞ → p⁻¹ + q⁻¹ = 1 →
      ∀ f g : lp (fun _ : ℕ => ℂ) ∞, Memℓp (f : ℕ → ℂ) p → Memℓp (g : ℕ → ℂ) q →
        ∑' n, Acl ∞ f n * g n = ∑' n, f n * Acl ∞ g n :=
    fun p q hp hpi hpq f g hf hg => pair hp hpi hpq f g hf hg
  have hS4 : ∀ f g : lp (fun _ : ℕ => ℂ) ∞, (∀ n, g n = starRingEnd ℂ (f n)) →
      ∀ n, Acl ∞ g n = starRingEnd ℂ (Acl ∞ f n) :=
    fun f g hfg n => conjA f g hfg n
  have hT : ∀ (f : lp (fun _ : ℕ => ℂ) ∞) (g : lp (fun _ : ℕ => ℂ) ∞),
      (∀ n, g n = f n) → ∀ n, Acl ∞ f n = Acl ∞ g n := by
    intro f g hfg n
    have e : (g : ℕ → ℂ) = f := funext hfg
    show A f n = A g n
    rw [e]
  have hspec : Complex.I ∈ spectrum ℂ (Acl ∞) := by
    rw [spectrum.mem_iff]
    intro hu
    obtain ⟨U, hU⟩ := hu
    let φ : lp (fun _ : ℕ => ℂ) ∞ := ⟨phi, phi_mem⟩
    have h0 : (U : lp (fun _ : ℕ => ℂ) ∞ →L[ℂ] lp (fun _ : ℕ => ℂ) ∞) φ = 0 := by
      rw [hU, Algebra.algebraMap_eq_smul_one]
      apply lp.ext
      funext m
      rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.one_apply, lp.coeFn_sub, lp.coeFn_smul, lp.coeFn_zero]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      show Complex.I * phi m - A phi m = 0
      rw [eigen]
      ring
    have hφ : φ = 0 := by
      have := congrArg (fun v => ((U⁻¹ : (lp (fun _ : ℕ => ℂ) ∞ →L[ℂ] lp (fun _ : ℕ => ℂ) ∞)ˣ) :
        lp (fun _ : ℕ => ℂ) ∞ →L[ℂ] lp (fun _ : ℕ => ℂ) ∞) v) h0
      simp only [map_zero] at this
      rw [← ContinuousLinearMap.mul_apply, Units.inv_mul, ContinuousLinearMap.one_apply] at this
      exact this
    have h00 := congrArg (fun v : lp (fun _ : ℕ => ℂ) ∞ => (v : ℕ → ℂ) 0) hφ
    have him : (phi 0).im = 3 / 2 := by
      simp [phi, psi]
      norm_num
    have : phi 0 = 0 := by
      simpa [φ] using h00
    rw [this] at him
    norm_num at him
  have := h (Acl ∞) hS1 hS2 hS3 hS4 ∞ (by simp) (Acl ∞) hT Complex.I hspec
  simp at this
