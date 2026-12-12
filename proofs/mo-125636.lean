import OMAStatements.S_mo_125636

open Filter Topology
open OMA.S_mo_125636

namespace MO125636

section Order

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {C : Set V}

private lemma le_refl' (hC : IsCone C) (x : V) : ConeLE C x x := by
  simpa [ConeLE] using hC.2.1

private lemma le_trans' (hC : IsCone C) {x y z : V}
    (hxy : ConeLE C x y) (hyz : ConeLE C y z) : ConeLE C x z := by
  have h := hC.2.2.2.2 _ hyz _ hxy
  simpa [ConeLE, sub_add_sub_cancel] using h

private lemma le_antisymm' (hC : IsCone C) {x y : V}
    (hxy : ConeLE C x y) (hyx : ConeLE C y x) : x = y := by
  have hneg : -(y - x) ∈ C := by simpa [ConeLE] using hyx
  have h0 : y - x = 0 := hC.2.2.2.1 _ hxy hneg
  exact (sub_eq_zero.mp h0).symm

omit [NormedSpace ℝ V] in
private lemma le_add_right' {x y : V} (z : V) (hxy : ConeLE C x y) :
    ConeLE C (x + z) (y + z) := by
  simpa [ConeLE, add_sub_add_right_eq_sub] using hxy

omit [NormedSpace ℝ V] in
private lemma le_add_left' {x y : V} (z : V) (hxy : ConeLE C x y) :
    ConeLE C (z + x) (z + y) := by
  simpa [ConeLE, add_sub_add_left_eq_sub] using hxy

private lemma le_add' (hC : IsCone C) {x₁ y₁ x₂ y₂ : V}
    (h₁ : ConeLE C x₁ y₁) (h₂ : ConeLE C x₂ y₂) : ConeLE C (x₁ + x₂) (y₁ + y₂) :=
  le_trans' hC (le_add_right' x₂ h₁) (le_add_left' y₁ h₂)

omit [NormedSpace ℝ V] in
private lemma le_neg_iff {x y : V} : ConeLE C x y ↔ ConeLE C (-y) (-x) := by
  simp [ConeLE, sub_eq_add_neg, add_comm]

private lemma le_smul' (hC : IsCone C) {a : ℝ} (ha : 0 ≤ a) {x y : V}
    (hxy : ConeLE C x y) : ConeLE C (a • x) (a • y) := by
  have h := hC.2.2.1 a ha _ hxy
  simpa [ConeLE, smul_sub] using h

private lemma nonneg_of_smul_nonneg (hC : IsCone C) {a : ℝ} {x : V}
    (hx0 : ConeLE C 0 x) (hxne : x ≠ 0) (hax : ConeLE C 0 (a • x)) : 0 ≤ a := by
  by_contra hlt
  push Not at hlt
  have hpos : 0 ≤ -a := by linarith
  have h1 : (-a) • x ∈ C := hC.2.2.1 (-a) hpos x (by simpa [ConeLE] using hx0)
  have h2 : a • x ∈ C := by simpa [ConeLE] using hax
  have h3 : -(a • x) ∈ C := by simpa [neg_smul] using h1
  have h0 : a • x = 0 := hC.2.2.2.1 _ h2 h3
  rcases smul_eq_zero.mp h0 with ha0 | hx0'
  · linarith
  · exact hxne hx0'

private lemma le_of_tendsto (hC : IsCone C) {x y : ℕ → V} {a b : V}
    (hx : Tendsto x atTop (nhds a)) (hy : Tendsto y atTop (nhds b))
    (h : ∀ n, ConeLE C (x n) (y n)) : ConeLE C a b :=
  hC.1.mem_of_tendsto (hy.sub hx) (Eventually.of_forall h)

private lemma eq_zero_of_forall_nat_smul_le (hC : IsCone C) {x y : V}
    (hx0 : ConeLE C 0 x) (h : ∀ n : ℕ, ConeLE C ((n : ℝ) • x) y) : x = 0 := by
  have hmem : ∀ n : ℕ, 1 ≤ n → ((n : ℝ)⁻¹ • y - x) ∈ C := by
    intro n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    have h1 := hC.2.2.1 ((n : ℝ)⁻¹) (inv_nonneg.mpr hn0.le) _ (h n)
    have heq : (n : ℝ)⁻¹ • (y - (n : ℝ) • x) = (n : ℝ)⁻¹ • y - x := by
      rw [smul_sub, inv_smul_smul₀ (ne_of_gt hn0)]
    rwa [heq] at h1
  have htend : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • y - x) atTop (nhds (-x)) := by
    have h0 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (nhds (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • y) atTop (nhds ((0 : ℝ) • y)) :=
      h0.smul_const y
    simpa using h1.sub_const x
  have hneg : -x ∈ C := hC.1.mem_of_tendsto htend (eventually_atTop.mpr ⟨1, hmem⟩)
  have hxC : x ∈ C := by simpa [ConeLE] using hx0
  exact hC.2.2.2.1 x hxC hneg

private lemma le_of_sSup_smul (hC : IsCone C) {x y : V}
    (hx0 : ConeLE C 0 x) (hy0 : ConeLE C 0 y) (hxne : x ≠ 0) :
    ∃ t : ℝ, 0 ≤ t ∧ ConeLE C (t • x) y ∧ ∀ s : ℝ, ConeLE C (s • x) y → s ≤ t := by
  let S : Set ℝ := {s : ℝ | ConeLE C (s • x) y}
  have hS0 : (0 : ℝ) ∈ S := by simpa [S, ConeLE] using hy0
  have hS_bdd : BddAbove S := by
    by_contra hnb
    rw [bddAbove_def] at hnb
    push Not at hnb
    have hall : ∀ n : ℕ, ConeLE C ((n : ℝ) • x) y := by
      intro n
      obtain ⟨s, hsS, hns⟩ := hnb (n : ℝ)
      have hdiff : ConeLE C ((n : ℝ) • x) (s • x) := by
        have h1 : 0 ≤ s - (n : ℝ) := sub_nonneg.mpr hns.le
        have h2 := hC.2.2.1 (s - (n : ℝ)) h1 x (by simpa [ConeLE] using hx0)
        simpa [ConeLE, sub_smul] using h2
      exact le_trans' hC hdiff hsS
    exact hxne (eq_zero_of_forall_nat_smul_le hC hx0 hall)
  refine ⟨sSup S, le_csSup hS_bdd hS0, ?_, fun s hs => le_csSup hS_bdd hs⟩
  have hseq : ∀ n : ℕ, ∃ s ∈ S, sSup S - 1 / ((n : ℝ) + 1) < s := by
    intro n
    have hlt : sSup S - 1 / ((n : ℝ) + 1) < sSup S := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    exact exists_lt_of_lt_csSup ⟨0, hS0⟩ hlt
  choose seq hseqS hseq_gt using hseq
  have htend_seq : Tendsto seq atTop (nhds (sSup S)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun n : ℕ => sSup S - 1 / ((n : ℝ) + 1)) (h := fun _ => sSup S) ?_ tendsto_const_nhds
      (fun n => (hseq_gt n).le) (fun n => le_csSup hS_bdd (hseqS n))
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.sub h0
  exact le_of_tendsto hC (htend_seq.smul_const x) tendsto_const_nhds hseqS

end Order

section Lattice

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {C : Set V}

private noncomputable def csup (hM : Minihedral C) (x y : V) : V := by
  classical
  exact Classical.choose (hM {x, y})

omit [NormedSpace ℝ V] in
private lemma csup_spec (hM : Minihedral C) (x y : V) :
    ConeLE C x (csup hM x y) ∧ ConeLE C y (csup hM x y) ∧
    ∀ w, ConeLE C x w → ConeLE C y w → ConeLE C (csup hM x y) w := by
  classical
  have h := Classical.choose_spec (hM {x, y})
  refine ⟨h.1 x (by simp), h.1 y (by simp), fun w hxw hyw => h.2 w ?_⟩
  intro z hz
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl
  · exact hxw
  · exact hyw

private noncomputable def cinf (hM : Minihedral C) (x y : V) : V :=
  -csup hM (-x) (-y)

omit [NormedSpace ℝ V] in
private lemma cinf_spec (hM : Minihedral C) (x y : V) :
    ConeLE C (cinf hM x y) x ∧ ConeLE C (cinf hM x y) y ∧
    ∀ w, ConeLE C w x → ConeLE C w y → ConeLE C w (cinf hM x y) := by
  have h := csup_spec hM (-x) (-y)
  refine ⟨?_, ?_, fun w hwx hwy => ?_⟩
  · rw [cinf, le_neg_iff, neg_neg]; exact h.1
  · rw [cinf, le_neg_iff, neg_neg]; exact h.2.1
  · rw [le_neg_iff] at hwx hwy ⊢
    rw [cinf, neg_neg]
    exact h.2.2 (-w) hwx hwy

private lemma csup_comm (hC : IsCone C) (hM : Minihedral C) (x y : V) :
    csup hM x y = csup hM y x := by
  have h1 := csup_spec hM x y
  have h2 := csup_spec hM y x
  exact le_antisymm' hC (h1.2.2 _ h2.2.1 h2.1) (h2.2.2 _ h1.2.1 h1.1)

private lemma cinf_comm (hC : IsCone C) (hM : Minihedral C) (x y : V) :
    cinf hM x y = cinf hM y x := by
  simp [cinf, csup_comm hC hM]

private lemma csup_add_right (hC : IsCone C) (hM : Minihedral C) (x y z : V) :
    csup hM (x + z) (y + z) = csup hM x y + z := by
  have h1 := csup_spec hM (x + z) (y + z)
  have h2 := csup_spec hM x y
  refine le_antisymm' hC (h1.2.2 _ (le_add_right' z h2.1) (le_add_right' z h2.2.1)) ?_
  have h3 : ConeLE C x (csup hM (x + z) (y + z) - z) := by
    have := le_add_right' (-z) h1.1
    simpa [sub_eq_add_neg] using this
  have h4 : ConeLE C y (csup hM (x + z) (y + z) - z) := by
    have := le_add_right' (-z) h1.2.1
    simpa [sub_eq_add_neg] using this
  have h5 := le_add_right' z (h2.2.2 _ h3 h4)
  simpa [sub_add_cancel] using h5

private lemma cinf_add_right (hC : IsCone C) (hM : Minihedral C) (x y z : V) :
    cinf hM (x + z) (y + z) = cinf hM x y + z := by
  unfold cinf
  rw [neg_add, neg_add, csup_add_right hC hM (-x) (-y) (-z), neg_add, neg_neg]

private lemma csup_add_cinf (hC : IsCone C) (hM : Minihedral C) (x y : V) :
    csup hM x y + cinf hM x y = x + y := by
  have h1 : csup hM x y + (-(x + y)) = csup hM (-y) (-x) := by
    rw [← csup_add_right hC hM x y (-(x + y))]
    congr 1 <;> abel
  have h2 : csup hM (-y) (-x) = -cinf hM x y := by
    rw [csup_comm hC hM (-y) (-x)]
    simp [cinf]
  rw [h2] at h1
  have h3 : csup hM x y + cinf hM x y - (x + y) = 0 := by
    calc csup hM x y + cinf hM x y - (x + y)
        = (csup hM x y + -(x + y)) + cinf hM x y := by abel
      _ = -cinf hM x y + cinf hM x y := by rw [h1]
      _ = 0 := by abel
  exact sub_eq_zero.mp h3

private lemma csup_smul (hC : IsCone C) (hM : Minihedral C) {a : ℝ} (ha : 0 ≤ a) (x y : V) :
    csup hM (a • x) (a • y) = a • csup hM x y := by
  rcases eq_or_lt_of_le ha with rfl | hpos
  · have h := csup_spec hM (0 : V) 0
    have h0 : csup hM (0 : V) 0 = 0 :=
      le_antisymm' hC (h.2.2 0 (le_refl' hC 0) (le_refl' hC 0)) h.1
    simpa using h0
  · have h1 := csup_spec hM (a • x) (a • y)
    have h2 := csup_spec hM x y
    refine le_antisymm' hC (h1.2.2 _ (le_smul' hC ha h2.1) (le_smul' hC ha h2.2.1)) ?_
    have hx : ConeLE C x (a⁻¹ • csup hM (a • x) (a • y)) := by
      have := le_smul' hC (inv_nonneg.mpr ha) h1.1
      rwa [inv_smul_smul₀ (ne_of_gt hpos)] at this
    have hy : ConeLE C y (a⁻¹ • csup hM (a • x) (a • y)) := by
      have := le_smul' hC (inv_nonneg.mpr ha) h1.2.1
      rwa [inv_smul_smul₀ (ne_of_gt hpos)] at this
    have h3 := le_smul' hC ha (h2.2.2 _ hx hy)
    rwa [smul_inv_smul₀ (ne_of_gt hpos)] at h3

private lemma cinf_smul (hC : IsCone C) (hM : Minihedral C) {a : ℝ} (ha : 0 ≤ a) (x y : V) :
    cinf hM (a • x) (a • y) = a • cinf hM x y := by
  unfold cinf
  rw [← smul_neg, ← smul_neg, csup_smul hC hM ha (-x) (-y), smul_neg]

private lemma cinf_mono (hC : IsCone C) (hM : Minihedral C) {a₁ a₂ b₁ b₂ : V}
    (ha : ConeLE C a₁ a₂) (hb : ConeLE C b₁ b₂) :
    ConeLE C (cinf hM a₁ b₁) (cinf hM a₂ b₂) :=
  (cinf_spec hM a₂ b₂).2.2 _
    (le_trans' hC (cinf_spec hM a₁ b₁).1 ha)
    (le_trans' hC (cinf_spec hM a₁ b₁).2.1 hb)

private lemma cinf_add_le (hC : IsCone C) (hM : Minihedral C) {a b c : V}
    (ha : ConeLE C 0 a) (hb : ConeLE C 0 b) (hc : ConeLE C 0 c) :
    ConeLE C (cinf hM (a + b) c) (cinf hM a c + cinf hM b c) := by
  have hbc0 : ConeLE C 0 (cinf hM b c) := (cinf_spec hM b c).2.2 0 hb hc
  have h1 : ConeLE C (cinf hM (a + b) c) (a + cinf hM b c) := by
    have h_eq : a + cinf hM b c = cinf hM (b + a) (c + a) := by
      rw [cinf_add_right hC hM b c a, add_comm]
    rw [h_eq]
    refine (cinf_spec hM (b + a) (c + a)).2.2 _ ?_ ?_
    · rw [add_comm b a]; exact (cinf_spec hM (a + b) c).1
    · have hca : ConeLE C c (c + a) := by simpa using le_add_left' c ha
      exact le_trans' hC (cinf_spec hM (a + b) c).2.1 hca
  have h2 : ConeLE C (cinf hM (a + b) c) (c + cinf hM b c) := by
    have hcc : ConeLE C c (c + cinf hM b c) := by simpa using le_add_left' c hbc0
    exact le_trans' hC (cinf_spec hM (a + b) c).2.1 hcc
  have h3 := (cinf_spec hM (a + cinf hM b c) (c + cinf hM b c)).2.2 _ h1 h2
  rwa [cinf_add_right hC hM a c (cinf hM b c)] at h3

private lemma cinf_smul_zero (hC : IsCone C) (hM : Minihedral C) {x y : V}
    (hx : ConeLE C 0 x) (hy : ConeLE C 0 y) (hxy : cinf hM x y = 0)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    cinf hM (a • x) (b • y) = 0 := by
  let m : ℝ := max a b
  have hm : 0 ≤ m := le_trans ha (le_max_left a b)
  have hax : ConeLE C (a • x) (m • x) := by
    have := hC.2.2.1 (m - a) (sub_nonneg.mpr (le_max_left a b)) x (by simpa [ConeLE] using hx)
    simpa [ConeLE, sub_smul] using this
  have hby : ConeLE C (b • y) (m • y) := by
    have := hC.2.2.1 (m - b) (sub_nonneg.mpr (le_max_right a b)) y (by simpa [ConeLE] using hy)
    simpa [ConeLE, sub_smul] using this
  have h0 : ConeLE C 0 (cinf hM (a • x) (b • y)) :=
    (cinf_spec hM _ _).2.2 0 (by simpa using le_smul' hC ha hx) (by simpa using le_smul' hC hb hy)
  have hle : ConeLE C (cinf hM (a • x) (b • y)) 0 := by
    have h1 := cinf_mono hC hM hax hby
    rw [cinf_smul hC hM hm x y, hxy, smul_zero] at h1
    exact h1
  exact le_antisymm' hC hle h0

private lemma pos_sub_neg (hC : IsCone C) (hM : Minihedral C) (x : V) :
    csup hM x 0 - csup hM (-x) 0 = x := by
  have h1 : csup hM x 0 = csup hM 0 (-x) + x := by
    rw [← csup_add_right hC hM 0 (-x) x]
    simp
  rw [h1, csup_comm hC hM 0 (-x)]
  abel

private lemma cinf_pos_neg (hC : IsCone C) (hM : Minihedral C) (x : V) :
    cinf hM (csup hM x 0) (csup hM (-x) 0) = 0 := by
  have h1 : csup hM (-x) 0 = csup hM x 0 - x := by
    have h := pos_sub_neg hC hM x
    exact eq_sub_of_add_eq (by calc csup hM (-x) 0 + x = csup hM (-x) 0 + (csup hM x 0 - csup hM (-x) 0) := by rw [h]
      _ = csup hM x 0 := by abel)
  rw [h1, sub_eq_add_neg]
  have h2 : cinf hM (0 + csup hM x 0) (-x + csup hM x 0) =
      cinf hM 0 (-x) + csup hM x 0 := cinf_add_right hC hM 0 (-x) (csup hM x 0)
  have h3 : cinf hM (csup hM x 0) (csup hM x 0 + -x) = cinf hM 0 (-x) + csup hM x 0 := by
    simpa [add_comm] using h2
  rw [h3]
  have h4 : cinf hM 0 (-x) = -csup hM x 0 := by
    unfold cinf
    rw [neg_zero, neg_neg, csup_comm hC hM 0 x]
  rw [h4, neg_add_cancel]

private lemma list_sum_le_of_disj (hC : IsCone C) (hM : Minihedral C) {u : V}
    (hu0 : ConeLE C 0 u) (L : List V)
    (h0 : ∀ x ∈ L, ConeLE C 0 x) (hu : ∀ x ∈ L, ConeLE C x u)
    (hdisj : L.Pairwise (fun x y => cinf hM x y = 0)) :
    ConeLE C 0 L.sum ∧ ConeLE C L.sum u ∧
    ∀ z, ConeLE C 0 z → (∀ x ∈ L, cinf hM x z = 0) → cinf hM L.sum z = 0 := by
  induction L with
  | nil =>
    refine ⟨le_refl' hC 0, hu0, fun z hz _ => ?_⟩
    have h := cinf_spec hM 0 z
    exact le_antisymm' hC h.1 (h.2.2 0 (le_refl' hC 0) hz)
  | cons a tl ih =>
    rw [List.pairwise_cons] at hdisj
    have ha0 : ConeLE C 0 a := h0 a List.mem_cons_self
    have hau : ConeLE C a u := hu a List.mem_cons_self
    obtain ⟨htl0, htlu, htl_inf⟩ := ih
      (fun x hx => h0 x (List.mem_cons_of_mem a hx))
      (fun x hx => hu x (List.mem_cons_of_mem a hx))
      hdisj.2
    have ha_tl : cinf hM a tl.sum = 0 := by
      rw [cinf_comm hC hM]
      exact htl_inf a ha0 (fun x hx => by rw [cinf_comm hC hM]; exact hdisj.1 x hx)
    have hsum_eq : a + tl.sum = csup hM a tl.sum := by
      have h := csup_add_cinf hC hM a tl.sum
      rw [ha_tl, add_zero] at h
      exact h.symm
    refine ⟨?_, ?_, ?_⟩
    · simpa [List.sum_cons] using le_add' hC ha0 htl0
    · rw [List.sum_cons, hsum_eq]
      exact (csup_spec hM a tl.sum).2.2 u hau htlu
    · intro z hz hxz
      rw [List.sum_cons]
      have hle : ConeLE C (cinf hM (a + tl.sum) z) (cinf hM a z + cinf hM tl.sum z) :=
        cinf_add_le hC hM ha0 htl0 hz
      have haz : cinf hM a z = 0 := hxz a List.mem_cons_self
      have htlz : cinf hM tl.sum z = 0 :=
        htl_inf z hz (fun x hx => hxz x (List.mem_cons_of_mem a hx))
      rw [haz, htlz, add_zero] at hle
      have hge : ConeLE C 0 (cinf hM (a + tl.sum) z) :=
        (cinf_spec hM _ _).2.2 0 (by simpa using le_add' hC ha0 htl0) hz
      exact le_antisymm' hC hle hge

private lemma list_mem_le_sum (hC : IsCone C) (L : List V)
    (h0 : ∀ x ∈ L, ConeLE C 0 x) {a : V} (ha : a ∈ L) : ConeLE C a L.sum := by
  induction L with
  | nil => cases ha
  | cons x tl ih =>
    rw [List.sum_cons]
    have hx0 : ConeLE C 0 x := h0 x List.mem_cons_self
    have htl0 : ConeLE C 0 tl.sum := by
      clear ih ha hx0
      induction tl with
      | nil => exact le_refl' hC 0
      | cons y ys ihy =>
        rw [List.sum_cons]
        simpa using le_add' hC (h0 y (List.mem_cons_of_mem x List.mem_cons_self))
          (ihy (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact h0 z List.mem_cons_self
            · exact h0 z (List.mem_cons_of_mem x (List.mem_cons_of_mem y hz'))))
    rcases List.mem_cons.mp ha with rfl | ha'
    · simpa using le_add_left' a htl0
    · have h1 := ih (fun z hz => h0 z (List.mem_cons_of_mem x hz)) ha'
      exact le_trans' hC (by simpa using le_add_right' a hx0) (le_add_left' x h1)

end Lattice

section MainProof

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {C : Set V}

private lemma no_inf_disj_seq (hC : IsCone C) (hS : Solid C) (hM : Minihedral C) (hR : Regular C)
    (e : ℕ → V) (he0 : ∀ n, ConeLE C 0 (e n)) (hene : ∀ n, e n ≠ 0)
    (hdisj : ∀ i j, i ≠ j → cinf hM (e i) (e j) = 0) : False := by
  obtain ⟨u, hu_int⟩ := hS
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior u hu_int
  have hballC : Metric.ball u r ⊆ C := hball.trans interior_subset
  have hu0 : ConeLE C 0 u := by simpa [ConeLE] using interior_subset hu_int
  have hunit : ∀ x : V, ‖x‖ < r → ConeLE C x u := by
    intro x hx
    have hmem : u - x ∈ Metric.ball u r := by
      rw [Metric.mem_ball, dist_eq_norm]
      simpa [sub_sub_cancel_left] using hx
    exact hballC hmem
  have hscale : ∀ n, ∃ t : ℝ, 0 < t ∧ ConeLE C (t • e n) u ∧ r / 2 ≤ ‖t • e n‖ := by
    intro n
    obtain ⟨t, ht0, htu, hmax⟩ := le_of_sSup_smul hC (he0 n) hu0 (hene n)
    have hen_pos : 0 < ‖e n‖ := norm_pos_iff.mpr (hene n)
    have hsmall : r / (2 * ‖e n‖) ≤ t := by
      apply hmax
      apply hunit
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have : r / (2 * ‖e n‖) * ‖e n‖ = r / 2 := by field_simp
      linarith
    have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) hsmall
    have hge : r / 2 ≤ ‖t • e n‖ := by
      by_contra hlt
      push Not at hlt
      have h2norm : ‖(2 * t) • e n‖ < r := by
        rw [mul_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        linarith
      have h2le : 2 * t ≤ t := hmax (2 * t) (hunit _ h2norm)
      linarith
    exact ⟨t, ht_pos, htu, hge⟩
  choose t ht_pos htu hnorm using hscale
  let f : ℕ → V := fun n => t n • e n
  have hf0 : ∀ n, ConeLE C 0 (f n) := fun n => by
    simpa [f] using le_smul' hC (ht_pos n).le (he0 n)
  have hf_disj : ∀ i j, i ≠ j → cinf hM (f i) (f j) = 0 := fun i j hij =>
    cinf_smul_zero hC hM (he0 i) (he0 j) (hdisj i j hij) (ht_pos i).le (ht_pos j).le
  let s : ℕ → V := fun N => ((List.range N).map f).sum
  have hs_succ : ∀ N, s (N + 1) = s N + f N := by
    intro N
    simp [s, List.range_succ]
  have hs_mono : ∀ N, ConeLE C (s N) (s (N + 1)) := by
    intro N
    rw [hs_succ]
    simpa using le_add_left' (s N) (hf0 N)
  have hs_le : ∀ N, ConeLE C (s N) u := by
    intro N
    have hpw : ((List.range N).map f).Pairwise (fun x y => cinf hM x y = 0) := by
      rw [List.pairwise_map]
      exact List.pairwise_lt_range.imp fun {a b} hab => hf_disj a b (ne_of_lt hab)
    exact (list_sum_le_of_disj hC hM hu0 ((List.range N).map f)
      (by intro x hx; obtain ⟨n, _, rfl⟩ := List.mem_map.mp hx; exact hf0 n)
      (by intro x hx; obtain ⟨n, _, rfl⟩ := List.mem_map.mp hx; exact htu n)
      hpw).2.1
  obtain ⟨L, hL⟩ := hR s u hs_mono hs_le
  have hf_tend : Tendsto f atTop (nhds 0) := by
    have hsub : Tendsto (fun N => s (N + 1) - s N) atTop (nhds (L - L)) :=
      (hL.comp (tendsto_add_atTop_nat 1)).sub hL
    have heq : (fun N => s (N + 1) - s N) = f := by
      funext N
      rw [hs_succ, add_sub_cancel_left]
    rw [heq, sub_self] at hsub
    exact hsub
  have hnorm_tend : Tendsto (fun N => ‖f N‖) atTop (nhds 0) := by
    simpa using hf_tend.norm
  have hle0 : r / 2 ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hnorm_tend hnorm
  linarith

private def IsAtom (C : Set V) (a : V) : Prop :=
  ConeLE C 0 a ∧ a ≠ 0 ∧ ∀ x, ConeLE C 0 x → ConeLE C x a → ∃ t : ℝ, x = t • a

private lemma not_atom_split (hC : IsCone C) (hM : Minihedral C) {a : V}
    (ha0 : ConeLE C 0 a) (hane : a ≠ 0) (hna : ¬ IsAtom C a) :
    ∃ b c : V, ConeLE C 0 b ∧ b ≠ 0 ∧ ConeLE C b a ∧
      ConeLE C 0 c ∧ c ≠ 0 ∧ ConeLE C c a ∧ cinf hM b c = 0 := by
  have hnx : ¬ ∀ x, ConeLE C 0 x → ConeLE C x a → ∃ t : ℝ, x = t • a :=
    fun h => hna ⟨ha0, hane, h⟩
  push Not at hnx
  obtain ⟨x, hx0, hxa, hx_not_smul⟩ := hnx
  obtain ⟨t0, ht0, ht0x, ht0_max⟩ := le_of_sSup_smul hC ha0 hx0 hane
  let y : V := x - t0 • a
  have hy0 : ConeLE C 0 y := by simpa [y, ConeLE] using ht0x
  have hyne : y ≠ 0 := by
    intro hy
    exact hx_not_smul t0 (sub_eq_zero.mp hy)
  have hya : ConeLE C y a := by
    have ht0a0 : ConeLE C 0 (t0 • a) := by simpa using le_smul' hC ht0 ha0
    have hyx : ConeLE C y x := by
      have := le_add_left' y ht0a0
      simpa [y, sub_add_cancel] using this
    exact le_trans' hC hyx hxa
  have hex_n : ∃ n : ℕ, ¬ ConeLE C ((n : ℝ) • y) a := by
    by_contra hall
    push Not at hall
    exact hyne (eq_zero_of_forall_nat_smul_le hC hy0 hall)
  obtain ⟨n, hn⟩ := hex_n
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    subst hn0
    exact hn (by simpa using ha0)
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  let ε : ℝ := (n : ℝ)⁻¹
  have hε_pos : 0 < ε := inv_pos.mpr hnR
  have hnot_y_le : ¬ ConeLE C y (ε • a) := by
    intro hle
    have h1 := le_smul' hC hnR.le hle
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hnR), one_smul] at h1
    exact hn h1
  have hnot_a_le : ¬ ConeLE C (ε • a) y := by
    intro hle
    have h1 := le_add_right' (t0 • a) hle
    have heq : ε • a + t0 • a = (t0 + ε) • a := by rw [add_smul, add_comm]
    have heq2 : y + t0 • a = x := sub_add_cancel x (t0 • a)
    rw [heq, heq2] at h1
    have hmax := ht0_max (t0 + ε) h1
    linarith
  let b : V := csup hM (y - ε • a) 0
  let c0 : V := csup hM (ε • a - y) 0
  have hb0 : ConeLE C 0 b := (csup_spec hM _ _).2.1
  have hc00 : ConeLE C 0 c0 := (csup_spec hM _ _).2.1
  have hbne : b ≠ 0 := by
    intro hb
    have hle : ConeLE C (y - ε • a) 0 := by
      rw [← hb]; exact (csup_spec hM _ _).1
    have h1 := le_add_right' (ε • a) hle
    simpa [sub_add_cancel] using hnot_y_le (by simpa [sub_add_cancel] using h1)
  have hc0ne : c0 ≠ 0 := by
    intro hc0
    have hle : ConeLE C (ε • a - y) 0 := by
      rw [← hc0]; exact (csup_spec hM _ _).1
    have h1 := le_add_right' y hle
    exact hnot_a_le (by simpa [sub_add_cancel] using h1)
  have hba : ConeLE C b a := by
    refine (csup_spec hM _ _).2.2 a ?_ ha0
    have hεa0 : ConeLE C 0 (ε • a) := by simpa using le_smul' hC hε_pos.le ha0
    have hy1 : ConeLE C (y - ε • a) y := by
      have := le_add_left' (y - ε • a) hεa0
      simpa [sub_add_cancel] using this
    exact le_trans' hC hy1 hya
  have hc0a : ConeLE C c0 (ε • a) := by
    refine (csup_spec hM _ _).2.2 (ε • a) ?_ (by simpa using le_smul' hC hε_pos.le ha0)
    have := le_add_left' (ε • a - y) hy0
    simpa [sub_add_cancel] using this
  have hbc0 : cinf hM b c0 = 0 := by
    have heq : ε • a - y = -(y - ε • a) := by abel
    change cinf hM (csup hM (y - ε • a) 0) (csup hM (ε • a - y) 0) = 0
    rw [heq]
    exact cinf_pos_neg hC hM (y - ε • a)
  let c : V := ε⁻¹ • c0
  have hc0 : ConeLE C 0 c := by simpa [c] using le_smul' hC (inv_nonneg.mpr hε_pos.le) hc00
  have hcne : c ≠ 0 := by
    intro hc
    rcases smul_eq_zero.mp hc with hinv | h0
    · exact (inv_ne_zero (ne_of_gt hε_pos)) hinv
    · exact hc0ne h0
  have hca : ConeLE C c a := by
    have h1 := le_smul' hC (inv_nonneg.mpr hε_pos.le) hc0a
    rwa [inv_smul_smul₀ (ne_of_gt hε_pos)] at h1
  have hbc : cinf hM b c = 0 := by
    have h1 := cinf_smul_zero hC hM hb0 hc00 hbc0 (by norm_num : (0 : ℝ) ≤ 1)
      (inv_nonneg.mpr hε_pos.le)
    rwa [one_smul] at h1
  exact ⟨b, c, hb0, hbne, hba, hc0, hcne, hca, hbc⟩

private lemma exists_atom_le (hC : IsCone C) (hS : Solid C) (hM : Minihedral C) (hR : Regular C)
    {y : V} (hy0 : ConeLE C 0 y) (hyne : y ≠ 0) :
    ∃ a : V, IsAtom C a ∧ ConeLE C a y := by
  by_contra hno
  push Not at hno
  let P : Type _ := {z : V // ConeLE C 0 z ∧ z ≠ 0 ∧ ConeLE C z y}
  have hstep : ∀ p : P, ∃ b : V, ∃ q : P,
      ConeLE C 0 b ∧ b ≠ 0 ∧ ConeLE C b p.1 ∧ ConeLE C q.1 p.1 ∧ cinf hM b q.1 = 0 := by
    intro p
    have hna : ¬ IsAtom C p.1 := fun ha => hno p.1 ha p.2.2.2
    obtain ⟨b, c, hb0, hbne, hbp, hc0, hcne, hcp, hbc⟩ :=
      not_atom_split hC hM p.2.1 p.2.2.1 hna
    exact ⟨b, ⟨c, hc0, hcne, le_trans' hC hcp p.2.2.2⟩, hb0, hbne, hbp, hcp, hbc⟩
  choose fB fQ hfB0 hfBne hfBle hfQle hfdisj using hstep
  let seqP : ℕ → P := Nat.rec ⟨y, hy0, hyne, le_refl' hC y⟩ (fun _ p => fQ p)
  let e : ℕ → V := fun n => fB (seqP n)
  have hP_anti : ∀ i j, i ≤ j → ConeLE C (seqP j).1 (seqP i).1 := by
    intro i j hij
    induction hij with
    | refl => exact le_refl' hC _
    | @step k _ ih => exact le_trans' hC (hfQle (seqP k)) ih
  have hdisj_e : ∀ i j, i ≠ j → cinf hM (e i) (e j) = 0 := by
    have hlt : ∀ i j, i < j → cinf hM (e i) (e j) = 0 := by
      intro i j hij
      have hej_le : ConeLE C (e j) (seqP (i + 1)).1 :=
        le_trans' hC (hfBle (seqP j)) (hP_anti (i + 1) j hij)
      have h0 : ConeLE C 0 (cinf hM (e i) (e j)) :=
        (cinf_spec hM _ _).2.2 0 (hfB0 (seqP i)) (hfB0 (seqP j))
      have hle : ConeLE C (cinf hM (e i) (e j)) 0 := by
        have h1 := cinf_mono hC hM (le_refl' hC (e i)) hej_le
        have h2 : cinf hM (e i) (seqP (i + 1)).1 = 0 := hfdisj (seqP i)
        rwa [h2] at h1
      exact le_antisymm' hC hle h0
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt i j h
    · rw [cinf_comm hC hM]; exact hlt j i h
  exact no_inf_disj_seq hC hS hM hR e (fun n => hfB0 (seqP n)) (fun n => hfBne (seqP n)) hdisj_e

private lemma exists_maximal_atom_list (hC : IsCone C) (hS : Solid C)
    (hM : Minihedral C) (hR : Regular C) :
    ∃ L : List V, (∀ a ∈ L, IsAtom C a) ∧ L.Pairwise (fun x y => cinf hM x y = 0) ∧
      ∀ b : V, IsAtom C b → ∃ a ∈ L, cinf hM a b ≠ 0 := by
  by_contra hno
  push Not at hno
  let Q : Type _ := {L : List V // (∀ a ∈ L, IsAtom C a) ∧ L.Pairwise (fun x y => cinf hM x y = 0)}
  have hstep : ∀ q : Q, ∃ b : V, IsAtom C b ∧ ∀ a ∈ q.1, cinf hM a b = 0 := fun q =>
    hno q.1 q.2.1 q.2.2
  choose nextB hnextA hnextD using hstep
  let recQ : ℕ → Q := Nat.rec ⟨[], by simp, List.Pairwise.nil⟩ (fun _ q =>
    ⟨nextB q :: q.1,
      fun a ha => by
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact hnextA q
        · exact q.2.1 a ha',
      List.pairwise_cons.mpr ⟨fun a ha => by
        rw [cinf_comm hC hM]; exact hnextD q a ha, q.2.2⟩⟩)
  let e : ℕ → V := fun n => nextB (recQ n)
  have hmem : ∀ i j, i < j → e i ∈ (recQ j).1 := by
    intro i j hij
    induction hij with
    | refl => exact List.mem_cons_self
    | @step k _ ih => exact List.mem_cons_of_mem _ ih
  have hdisj : ∀ i j, i ≠ j → cinf hM (e i) (e j) = 0 := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hnextD (recQ j) (e i) (hmem i j h)
    · rw [cinf_comm hC hM]; exact hnextD (recQ i) (e j) (hmem j i h)
  exact no_inf_disj_seq hC hS hM hR e
    (fun n => (hnextA (recQ n)).1) (fun n => (hnextA (recQ n)).2.1) hdisj

end MainProof

end MO125636

theorem OMA.solution : type_of% @OMA.S_mo_125636.main := by
  intro V _ _ _ hinf C hC hS hM hR
  classical
  obtain ⟨L, hLa, hLpw, hLmax⟩ := MO125636.exists_maximal_atom_list hC hS hM hR
  have hspan_nonneg : ∀ y : V, ConeLE C 0 y → y ∈ Submodule.span ℝ (L.toFinset : Set V) := by
    intro y hy0
    have hcoeff : ∀ a : V, ∃ t : ℝ, 0 ≤ t ∧
        (MO125636.IsAtom C a → ConeLE C (t • a) y ∧ ∀ s : ℝ, ConeLE C (s • a) y → s ≤ t) := by
      intro a
      by_cases ha : MO125636.IsAtom C a
      · obtain ⟨t, ht0, hty, htmax⟩ := MO125636.le_of_sSup_smul hC ha.1 hy0 ha.2.1
        exact ⟨t, ht0, fun _ => ⟨hty, htmax⟩⟩
      · exact ⟨0, le_rfl, fun h => absurd h ha⟩
    choose t ht0 ht_spec using hcoeff
    let M : List V := L.map (fun a => t a • a)
    have hM0 : ∀ z ∈ M, ConeLE C 0 z := by
      intro z hz
      obtain ⟨a, haL, rfl⟩ := List.mem_map.mp hz
      exact by simpa using MO125636.le_smul' hC (ht0 a) (hLa a haL).1
    have hMy : ∀ z ∈ M, ConeLE C z y := by
      intro z hz
      obtain ⟨a, haL, rfl⟩ := List.mem_map.mp hz
      exact (ht_spec a (hLa a haL)).1
    have hMpw : M.Pairwise (fun x z => MO125636.cinf hM x z = 0) := by
      rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ hLpw
      intro a b haL hbL hab
      exact MO125636.cinf_smul_zero hC hM (hLa a haL).1 (hLa b hbL).1 hab (ht0 a) (ht0 b)
    have hMy_sum : ConeLE C M.sum y :=
      (MO125636.list_sum_le_of_disj hC hM hy0 M hM0 hMy hMpw).2.1
    let r : V := y - M.sum
    have hr0 : ConeLE C 0 r := by simpa [r, ConeLE] using hMy_sum
    have hr_zero : r = 0 := by
      by_contra hrne
      obtain ⟨b, hbA, hbr⟩ := MO125636.exists_atom_le hC hS hM hR hr0 hrne
      obtain ⟨a, haL, hab_ne⟩ := hLmax b hbA
      have haA : MO125636.IsAtom C a := hLa a haL
      have hinf_le_a : ConeLE C (MO125636.cinf hM r a) a := (MO125636.cinf_spec hM r a).2.1
      have hinf_ge_0 : ConeLE C 0 (MO125636.cinf hM r a) :=
        (MO125636.cinf_spec hM r a).2.2 0 hr0 haA.1
      obtain ⟨ε, hε⟩ := haA.2.2 (MO125636.cinf hM r a) hinf_ge_0 hinf_le_a
      have hε_nn : 0 ≤ ε :=
        MO125636.nonneg_of_smul_nonneg hC haA.1 haA.2.1 (by rwa [← hε])
      have hε_eq0 : ε = 0 := by
        by_contra hεne
        have hε_pos : 0 < ε := lt_of_le_of_ne hε_nn (Ne.symm hεne)
        have hεa_le_r : ConeLE C (ε • a) r := by
          rw [← hε]; exact (MO125636.cinf_spec hM r a).1
        have hta_le_M : ConeLE C (t a • a) M.sum :=
          MO125636.list_mem_le_sum hC M hM0 (List.mem_map.mpr ⟨a, haL, rfl⟩)
        have h1 : ConeLE C (t a • a + ε • a) (M.sum + r) :=
          MO125636.le_add' hC hta_le_M hεa_le_r
        have h2 : ConeLE C ((t a + ε) • a) y := by
          simpa [add_smul, r, add_sub_cancel] using h1
        have h3 := (ht_spec a haA).2 (t a + ε) h2
        linarith
      have hinf_ra : MO125636.cinf hM r a = 0 := by rw [hε, hε_eq0, zero_smul]
      have hinf_ab : MO125636.cinf hM a b = 0 := by
        have h0 : ConeLE C 0 (MO125636.cinf hM a b) :=
          (MO125636.cinf_spec hM a b).2.2 0 haA.1 hbA.1
        have hle : ConeLE C (MO125636.cinf hM a b) 0 := by
          have h1 := MO125636.cinf_mono hC hM (MO125636.le_refl' hC a) hbr
          rw [MO125636.cinf_comm hC hM a r, hinf_ra] at h1
          exact h1
        exact MO125636.le_antisymm' hC hle h0
      exact hab_ne hinf_ab
    have hy_eq : y = M.sum := (sub_eq_zero.mp hr_zero)
    rw [hy_eq]
    have hM_span : ∀ l : List V, (∀ a ∈ l, a ∈ L) →
        (l.map (fun a => t a • a)).sum ∈ Submodule.span ℝ (L.toFinset : Set V) := by
      intro l hl
      induction l with
      | nil => exact Submodule.zero_mem _
      | cons a tl ihl =>
        rw [List.map_cons, List.sum_cons]
        refine Submodule.add_mem _ ?_ (ihl fun x hx => hl x (List.mem_cons_of_mem a hx))
        refine Submodule.smul_mem _ (t a) (Submodule.subset_span ?_)
        simpa using hl a List.mem_cons_self
    exact hM_span L (fun _ h => h)
  have htop : Submodule.span ℝ (L.toFinset : Set V) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx_eq : x = MO125636.csup hM x 0 - MO125636.csup hM (-x) 0 :=
      (MO125636.pos_sub_neg hC hM x).symm
    rw [hx_eq]
    exact Submodule.sub_mem _
      (hspan_nonneg _ (MO125636.csup_spec hM x 0).2.1)
      (hspan_nonneg _ (MO125636.csup_spec hM (-x) 0).2.1)
  have hfin : FiniteDimensional ℝ V := by
    have hfg : (⊤ : Submodule ℝ V).FG := ⟨L.toFinset, htop⟩
    exact Module.Finite.of_fg_top hfg
  exact hinf hfin
