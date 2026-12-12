import OMAStatements.S_mo_155086
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

open OMA.S_mo_155086

private lemma bilinear_zero_left {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : V → V → ℝ} (hB : IsBilinear B) (y : V) : B 0 y = 0 := by
  have h := hB.2.1 0 0 y
  simpa using h

private lemma bilinear_zero_right {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : V → V → ℝ} (hB : IsBilinear B) (x : V) : B x 0 = 0 := by
  have h := hB.2.2.2 0 x 0
  simpa using h

private lemma bilinear_neg_left {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : V → V → ℝ} (hB : IsBilinear B) (x y : V) : B (-x) y = -B x y := by
  have h := hB.2.1 (-1) x y
  simpa using h

private lemma bilinear_sub_left {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : V → V → ℝ} (hB : IsBilinear B) (x₁ x₂ y : V) :
    B (x₁ - x₂) y = B x₁ y - B x₂ y := by
  rw [sub_eq_add_neg, hB.1, bilinear_neg_left hB, sub_eq_add_neg]

private lemma bilinear_neg_right {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : V → V → ℝ} (hB : IsBilinear B) (x y : V) : B x (-y) = -B x y := by
  have h := hB.2.2.2 (-1) x y
  simpa using h

private lemma bilinear_sub_right {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : V → V → ℝ} (hB : IsBilinear B) (x y₁ y₂ : V) :
    B x (y₁ - y₂) = B x y₁ - B x y₂ := by
  rw [sub_eq_add_neg, hB.2.2.1, bilinear_neg_right hB, sub_eq_add_neg]

private lemma bilinear_sum_left {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ι : Type*} [Fintype ι] {B : V → V → ℝ} (hB : IsBilinear B)
    (f : ι → V) (y : V) : B (∑ i : ι, f i) y = ∑ i : ι, B (f i) y := by
  classical
  have hgen : ∀ (s : Finset ι), B (∑ i ∈ s, f i) y = ∑ i ∈ s, B (f i) y := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [bilinear_zero_left hB]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hB.1, ih]
  exact hgen Finset.univ

private lemma bilinear_sum_right {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ι : Type*} [Fintype ι] {B : V → V → ℝ} (hB : IsBilinear B)
    (x : V) (f : ι → V) : B x (∑ i : ι, f i) = ∑ i : ι, B x (f i) := by
  classical
  have hgen : ∀ (s : Finset ι), B x (∑ i ∈ s, f i) = ∑ i ∈ s, B x (f i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [bilinear_zero_right hB]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hB.2.2.1, ih]
  exact hgen Finset.univ

private lemma alt_skew {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : V → V → ℝ} (hB : IsBilinear B) (halt : ∀ x, B x x = 0)
    (x y : V) : B x y = -B y x := by
  have h := halt (x + y)
  rw [hB.1, hB.2.2.1, hB.2.2.1, halt x, halt y] at h
  linarith

private lemma lie_zero_left {V : Type*} [AddCommGroup V] [Module ℝ V]
    {br : V → V → V} (hbr : IsLieBracket br) (y : V) : br 0 y = 0 := by
  have h := hbr.2.1 0 0 y
  simpa using h

private lemma lie_zero_right {V : Type*} [AddCommGroup V] [Module ℝ V]
    {br : V → V → V} (hbr : IsLieBracket br) (x : V) : br x 0 = 0 := by
  have h := hbr.2.2.2.1 0 x 0
  simpa using h

private lemma lie_skew {V : Type*} [AddCommGroup V] [Module ℝ V]
    {br : V → V → V} (hbr : IsLieBracket br) (x y : V) : br x y = -br y x := by
  have h := hbr.2.2.2.2.1 (x + y)
  rw [hbr.1, hbr.2.2.1, hbr.2.2.1, hbr.2.2.2.2.1 x, hbr.2.2.2.2.1 y, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

-- =========================================================================
-- Part 1: Borel-Chu reductive splitting theorem
-- =========================================================================

private lemma borel_chu_splitting
    (Z S : Type) [AddCommGroup Z] [Module ℝ Z] [AddCommGroup S] [Module ℝ S]
    (brS : S → S → S) (hbrS : IsLieBracket brS) (hperf : IsPerfectLie brS)
    (ω : (Z × S) → (Z × S) → ℝ)
    (hω : IsCE2Cocycle (fun a b : Z × S => ((0 : Z), brS a.2 b.2)) ω) :
    (∀ (z : Z) (s : S), ω (z, 0) (0, s) = 0 ∧ ω (0, s) (z, 0) = 0) ∧
    (∀ (z₁ z₂ : Z) (s₁ s₂ : S),
      ω (z₁, s₁) (z₂, s₂) = ω (z₁, 0) (z₂, 0) + ω (0, s₁) (0, s₂)) ∧
    (∀ (z : Z) (s : S),
      (z, s) ∈ sympKernel ω ↔
        z ∈ sympKernel (fun a b => ω (a, 0) (b, 0)) ∧
        s ∈ sympKernel (fun a b => ω (0, a) (0, b))) := by
  have hcross1 : ∀ (z : Z) (s : S), ω (z, 0) (0, s) = 0 := by
    intro z s
    obtain ⟨k, x, y, hs⟩ := hperf s
    have hsum_eq : ((0 : Z), s) = ∑ i : Fin k, ((0 : Z), brS (x i) (y i)) := by
      rw [hs]
      have hgen : ∀ (t : Finset (Fin k)),
          ((0 : Z), ∑ i ∈ t, brS (x i) (y i)) = ∑ i ∈ t, ((0 : Z), brS (x i) (y i)) := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp
        | @insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
          simp
      exact hgen Finset.univ
    rw [hsum_eq, bilinear_sum_right hω.1]
    apply Finset.sum_eq_zero
    intro i _
    have hc := hω.2.2 (0, x i) (0, y i) (z, 0)
    simp only [lie_zero_right hbrS, lie_zero_left hbrS] at hc
    have hz1 : ω (0, 0) (0, x i) = 0 := bilinear_zero_left hω.1 (0, x i)
    have hz2 : ω (0, 0) (0, y i) = 0 := bilinear_zero_left hω.1 (0, y i)
    rw [hz1, hz2, add_zero, add_zero] at hc
    rw [alt_skew hω.1 hω.2.1, hc, neg_zero]
  have hcross : ∀ (z : Z) (s : S), ω (z, 0) (0, s) = 0 ∧ ω (0, s) (z, 0) = 0 := by
    intro z s
    refine ⟨hcross1 z s, ?_⟩
    rw [alt_skew hω.1 hω.2.1, hcross1 z s, neg_zero]
  have hdecomp : ∀ (z₁ z₂ : Z) (s₁ s₂ : S),
      ω (z₁, s₁) (z₂, s₂) = ω (z₁, 0) (z₂, 0) + ω (0, s₁) (0, s₂) := by
    intro z₁ z₂ s₁ s₂
    have h1 : (z₁, s₁) = (z₁, (0 : S)) + ((0 : Z), s₁) := by simp
    have h2 : (z₂, s₂) = (z₂, (0 : S)) + ((0 : Z), s₂) := by simp
    rw [h1, h2, hω.1.1, hω.1.2.2.1, hω.1.2.2.1, (hcross z₁ s₂).1, (hcross z₂ s₁).2]
    ring
  refine ⟨hcross, hdecomp, ?_⟩
  intro z s
  constructor
  · intro hker
    refine ⟨fun a => ?_, fun b => ?_⟩
    · have h := hker (a, 0)
      rw [hdecomp] at h
      have h0 : ω (0, s) (0, 0) = 0 := bilinear_zero_right hω.1 (0, s)
      rw [h0, add_zero] at h
      exact h
    · have h := hker (0, b)
      rw [hdecomp] at h
      have h0 : ω (z, 0) (0, 0) = 0 := bilinear_zero_right hω.1 (z, 0)
      rw [h0, zero_add] at h
      exact h
  · rintro ⟨hz, hs⟩ ⟨a, b⟩
    have hz' : ω (z, 0) (a, 0) = 0 := hz a
    have hs' : ω (0, s) (0, b) = 0 := hs b
    rw [hdecomp, hz', hs', add_zero]

-- =========================================================================
-- Part 2: General KKS coadjoint orbit theorem and semisimple obstruction
-- =========================================================================

private lemma kks_theorem
    (S : Type) [AddCommGroup S] [Module ℝ S]
    (br : S → S → S) (g : S → S → ℝ)
    (hbr : IsLieBracket br) (hg : IsAdInvariantInner br g) :
    (∀ w : S, IsCE2Cocycle br (kksForm br g w)) ∧
    (∀ w x : S, x ∈ sympKernel (kksForm br g w) ↔ br w x = 0) ∧
    (∀ w h x y : S, br w h = 0 →
      kksForm br g w (br h x) y + kksForm br g w x (br h y) = 0) ∧
    ((∃ s : S, s ≠ 0) → ∀ w : S, ∃ x : S, x ≠ 0 ∧ x ∈ sympKernel (kksForm br g w)) := by
  have hcocycle : ∀ w : S, IsCE2Cocycle br (kksForm br g w) := by
    intro w
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro x₁ x₂ y
      simp only [kksForm, hbr.1, hg.1.2.2.1]
    · intro c x y
      simp only [kksForm, hbr.2.1, hg.1.2.2.2]
    · intro x y₁ y₂
      simp only [kksForm, hbr.2.2.1, hg.1.2.2.1]
    · intro c x y
      simp only [kksForm, hbr.2.2.2.1, hg.1.2.2.2]
    · intro x
      simp only [kksForm, hbr.2.2.2.2.1, bilinear_zero_right hg.1]
    · intro x y z
      simp only [kksForm]
      rw [← hg.1.2.2.1, ← hg.1.2.2.1]
      have hjac := hbr.2.2.2.2.2 x y z
      have hsum : br (br x y) z + br (br y z) x + br (br z x) y = 0 := by
        rw [lie_skew hbr (br x y) z, lie_skew hbr (br y z) x, lie_skew hbr (br z x) y]
        have hperm : br z (br x y) + br x (br y z) + br y (br z x) = 0 := by
          rw [← hjac]
          abel
        rw [← neg_add, ← neg_add, hperm, neg_zero]
      rw [hsum, bilinear_zero_right hg.1]
  have hker : ∀ w x : S, x ∈ sympKernel (kksForm br g w) ↔ br w x = 0 := by
    intro w x
    constructor
    · intro hx
      apply hg.2.2.1
      intro y
      rw [hg.2.2.2]
      exact hx y
    · intro hwx y
      simp only [kksForm, ← hg.2.2.2, hwx, bilinear_zero_left hg.1]
  have hinv : ∀ w h x y : S, br w h = 0 →
      kksForm br g w (br h x) y + kksForm br g w x (br h y) = 0 := by
    intro w h x y hwh
    simp only [kksForm]
    rw [← hg.1.2.2.1]
    have hjac := hbr.2.2.2.2.2 h x y
    have hrel : br (br h x) y + br x (br h y) = br h (br x y) := by
      have h1 : br y (br h x) = -br (br h x) y := lie_skew hbr y (br h x)
      have h2 : br x (br y h) = -br x (br h y) := by
        rw [lie_skew hbr y h]
        have hneg : br x (-br h y) = -br x (br h y) := by
          have := hbr.2.2.2.1 (-1) x (br h y)
          simpa using this
        exact hneg
      rw [h1, h2] at hjac
      apply eq_of_sub_eq_zero
      have hneg := congrArg Neg.neg hjac
      simp only [neg_add, neg_neg, neg_zero] at hneg
      rw [← hneg]
      abel
    rw [hrel, ← hg.2.2.2, hwh, bilinear_zero_left hg.1]
  refine ⟨hcocycle, hker, hinv, ?_⟩
  rintro ⟨s, hs⟩ w
  by_cases hw : w = 0
  · refine ⟨s, hs, ?_⟩
    rw [hker, hw, lie_zero_left hbr]
  · refine ⟨w, hw, ?_⟩
    rw [hker, hbr.2.2.2.2.1]

-- =========================================================================
-- Part 3: Explicit Whitehead 2nd lemma and SO(3) / T^{2k} x SO(3) classification
-- =========================================================================

private lemma so3_isLieBracket : IsLieBracket so3Bracket := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x₁ x₂ y
    ext <;> simp only [so3Bracket, Prod.fst_add, Prod.snd_add] <;> ring
  · intro c x y
    ext <;> simp only [so3Bracket, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  · intro x y₁ y₂
    ext <;> simp only [so3Bracket, Prod.fst_add, Prod.snd_add] <;> ring
  · intro c x y
    ext <;> simp only [so3Bracket, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  · intro x
    ext <;> simp only [so3Bracket, Prod.fst_zero, Prod.snd_zero] <;> ring
  · intro x y z
    ext <;> simp only [so3Bracket, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] <;> ring

private lemma so3_isPerfectLie : IsPerfectLie so3Bracket := by
  intro ⟨a, b, c⟩
  refine ⟨3,
    fun i => match i with | ⟨0, _⟩ => ((0 : ℝ), 1, 0) | ⟨1, _⟩ => (0, 0, 1) | ⟨2, _⟩ => (1, 0, 0),
    fun i => match i with | ⟨0, _⟩ => ((0 : ℝ), 0, a) | ⟨1, _⟩ => (b, 0, 0) | ⟨2, _⟩ => (0, c, 0), ?_⟩
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [huniv]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.sum_singleton, Fin.reduceEq, or_self, not_false_eq_true, so3Bracket]
  ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring

private lemma so3_isAdInvariantInner : IsAdInvariantInner so3Bracket so3Dot := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x₁ x₂ y; simp only [so3Dot, Prod.fst_add, Prod.snd_add]; ring
  · intro c x y; simp only [so3Dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  · intro x y₁ y₂; simp only [so3Dot, Prod.fst_add, Prod.snd_add]; ring
  · intro c x y; simp only [so3Dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  · intro x y; simp only [so3Dot]; ring
  · intro ⟨a, b, c⟩ h
    have h1 := h (1, 0, 0)
    have h2 := h (0, 1, 0)
    have h3 := h (0, 0, 1)
    simp only [so3Dot] at h1 h2 h3
    ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> linarith
  · intro x y z; simp only [so3Dot, so3Bracket]; ring

private lemma so3_whitehead :
    ∀ ω : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ,
      IsCE2Cocycle so3Bracket ω ↔
        ∃! w : ℝ × ℝ × ℝ, ∀ x y, ω x y = kksForm so3Bracket so3Dot w x y := by
  intro ω
  constructor
  · intro hω
    let e₁ : ℝ × ℝ × ℝ := (1, 0, 0)
    let e₂ : ℝ × ℝ × ℝ := (0, 1, 0)
    let e₃ : ℝ × ℝ × ℝ := (0, 0, 1)
    let w : ℝ × ℝ × ℝ := (ω e₂ e₃, ω e₃ e₁, ω e₁ e₂)
    have hbasis : ∀ v : ℝ × ℝ × ℝ, v = v.1 • e₁ + v.2.1 • e₂ + v.2.2 • e₃ := by
      intro ⟨a, b, c⟩
      ext <;> simp [e₁, e₂, e₃]
    have hrep : ∀ x y, ω x y = kksForm so3Bracket so3Dot w x y := by
      intro x y
      conv_lhs => rw [hbasis x, hbasis y]
      simp only [hω.1.1, hω.1.2.1, hω.1.2.2.1, hω.1.2.2.2, hω.2.1]
      have h21 : ω e₂ e₁ = -ω e₁ e₂ := alt_skew hω.1 hω.2.1 e₂ e₁
      have h32 : ω e₃ e₂ = -ω e₂ e₃ := alt_skew hω.1 hω.2.1 e₃ e₂
      have h13 : ω e₁ e₃ = -ω e₃ e₁ := alt_skew hω.1 hω.2.1 e₁ e₃
      rw [h21, h32, h13]
      simp only [kksForm, so3Dot, so3Bracket, w]
      ring
    refine ⟨w, hrep, ?_⟩
    intro w' hw'
    have h1 : ω e₂ e₃ = w'.1 := by
      rw [hw' e₂ e₃]; simp [kksForm, so3Dot, so3Bracket, e₂, e₃]
    have h2 : ω e₃ e₁ = w'.2.1 := by
      rw [hw' e₃ e₁]; simp [kksForm, so3Dot, so3Bracket, e₃, e₁]
    have h3 : ω e₁ e₂ = w'.2.2 := by
      rw [hw' e₁ e₂]; simp [kksForm, so3Dot, so3Bracket, e₁, e₂]
    ext
    · exact h1.symm
    · exact h2.symm
    · exact h3.symm
  · rintro ⟨w, hw, _⟩
    have hfun : ω = kksForm so3Bracket so3Dot w := funext fun x => funext fun y => hw x y
    rw [hfun]
    exact (kks_theorem (ℝ × ℝ × ℝ) so3Bracket so3Dot
      so3_isLieBracket so3_isAdInvariantInner).1 w

private lemma so3_orbit_dichotomy (w : ℝ × ℝ × ℝ) :
    (w = 0 → ∀ x, x ∈ sympKernel (kksForm so3Bracket so3Dot w)) ∧
    (w ≠ 0 → ∀ x, x ∈ sympKernel (kksForm so3Bracket so3Dot w) ↔ ∃ c : ℝ, x = c • w) ∧
    (∃ x, x ≠ 0 ∧ x ∈ sympKernel (kksForm so3Bracket so3Dot w)) := by
  have hkks := kks_theorem (ℝ × ℝ × ℝ) so3Bracket so3Dot
    so3_isLieBracket so3_isAdInvariantInner
  refine ⟨?_, ?_, ?_⟩
  · intro hw x
    rw [hkks.2.1, hw]
    ext <;> simp [so3Bracket]
  · intro hw x
    rw [hkks.2.1]
    constructor
    · intro hwx
      rcases w with ⟨w₁, w₂, w₃⟩
      rcases x with ⟨x₁, x₂, x₃⟩
      have h1 : w₂ * x₃ - w₃ * x₂ = 0 := congrArg Prod.fst hwx
      have h2 : w₃ * x₁ - w₁ * x₃ = 0 := congrArg (fun p => p.2.1) hwx
      have h3 : w₁ * x₂ - w₂ * x₁ = 0 := congrArg (fun p => p.2.2) hwx
      by_cases hw1 : w₁ ≠ 0
      · refine ⟨x₁ / w₁, ?_⟩
        ext
        · simp only [Prod.smul_fst, smul_eq_mul]; field_simp [hw1]
        · simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul]; field_simp [hw1]; linarith
        · simp only [Prod.smul_snd, smul_eq_mul]; field_simp [hw1]; linarith
      · push Not at hw1
        by_cases hw2 : w₂ ≠ 0
        · refine ⟨x₂ / w₂, ?_⟩
          ext
          · simp only [Prod.smul_fst, smul_eq_mul]; field_simp [hw2]; linarith
          · simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul]; field_simp [hw2]
          · simp only [Prod.smul_snd, smul_eq_mul]; field_simp [hw2]; linarith
        · push Not at hw2
          have hw3 : w₃ ≠ 0 := by
            intro hw3
            apply hw
            ext <;> assumption
          refine ⟨x₃ / w₃, ?_⟩
          ext
          · simp only [Prod.smul_fst, smul_eq_mul]; field_simp [hw3]; linarith
          · simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul]; field_simp [hw3]; linarith
          · simp only [Prod.smul_snd, smul_eq_mul]; field_simp [hw3]
    · rintro ⟨c, rfl⟩
      ext <;> simp only [so3Bracket, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Prod.fst_zero, Prod.snd_zero] <;> ring
  · exact hkks.2.2.2 ⟨(1, 0, 0), by simp⟩ w

-- =========================================================================
-- Part 4: Torus parity theorem (even T^{2k} symplectic vs odd T^{2k+1} degenerate)
-- =========================================================================

private lemma torus_even_symplectic (k : ℕ) :
    IsCE2Cocycle (fun _ _ : Fin (2 * k) → ℝ => 0) (torusStdForm k) ∧
    ∀ u : Fin (2 * k) → ℝ, u ∈ sympKernel (torusStdForm k) → u = 0 := by
  have hbil : IsBilinear (torusStdForm k) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x₁ x₂ y
      simp only [torusStdForm, Pi.add_apply, ← Finset.sum_add_distrib]
      congr 1; ext i; ring
    · intro c x y
      simp only [torusStdForm, Pi.smul_apply, smul_eq_mul]
      have hmul : ∀ (s : Finset (Fin k)) (f : Fin k → ℝ),
          c * ∑ i ∈ s, f i = ∑ i ∈ s, c * f i := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mul_add, ih]
      rw [hmul]
      congr 1; ext i; ring
    · intro x y₁ y₂
      simp only [torusStdForm, Pi.add_apply, ← Finset.sum_add_distrib]
      congr 1; ext i; ring
    · intro c x y
      simp only [torusStdForm, Pi.smul_apply, smul_eq_mul]
      have hmul : ∀ (s : Finset (Fin k)) (f : Fin k → ℝ),
          c * ∑ i ∈ s, f i = ∑ i ∈ s, c * f i := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mul_add, ih]
      rw [hmul]
      congr 1; ext i; ring
  have hcoc : IsCE2Cocycle (fun _ _ : Fin (2 * k) → ℝ => 0) (torusStdForm k) := by
    refine ⟨hbil, ?_, ?_⟩
    · intro x
      simp only [torusStdForm]
      apply Finset.sum_eq_zero; intro i _; ring
    · intro x y z
      simp only [bilinear_zero_left hbil, add_zero]
  refine ⟨hcoc, ?_⟩
  intro u hu
  funext j
  by_cases hev : j.1 % 2 = 0
  · let i₀ : Fin k := ⟨j.1 / 2, by omega⟩
    let v : Fin (2 * k) → ℝ := fun t => if t.1 = 2 * i₀.1 + 1 then 1 else 0
    have hv := hu v
    simp only [torusStdForm] at hv
    have hsum : (∑ i : Fin k,
        (u ⟨2 * i.1, by omega⟩ * v ⟨2 * i.1 + 1, by omega⟩ -
         u ⟨2 * i.1 + 1, by omega⟩ * v ⟨2 * i.1, by omega⟩)) =
        u ⟨2 * i₀.1, by omega⟩ := by
      rw [Finset.sum_eq_single i₀]
      · simp [v]
      · intro i _ hi
        have hne1 : i.1 ≠ i₀.1 := fun h => hi (Fin.ext h)
        have hne2 : 2 * i.1 ≠ 2 * i₀.1 + 1 := by omega
        simp [v, hne1, hne2]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    rw [hsum] at hv
    have hj : (⟨2 * i₀.1, by omega⟩ : Fin (2 * k)) = j := by
      apply Fin.ext; simp only [i₀]; omega
    rwa [hj] at hv
  · let i₀ : Fin k := ⟨j.1 / 2, by omega⟩
    let v : Fin (2 * k) → ℝ := fun t => if t.1 = 2 * i₀.1 then 1 else 0
    have hv := hu v
    simp only [torusStdForm] at hv
    have hsum : (∑ i : Fin k,
        (u ⟨2 * i.1, by omega⟩ * v ⟨2 * i.1 + 1, by omega⟩ -
         u ⟨2 * i.1 + 1, by omega⟩ * v ⟨2 * i.1, by omega⟩)) =
        -u ⟨2 * i₀.1 + 1, by omega⟩ := by
      rw [Finset.sum_eq_single i₀]
      · simp [v]
      · intro i _ hi
        have hne1 : 2 * i.1 + 1 ≠ 2 * i₀.1 := by omega
        have hne2 : 2 * i.1 ≠ 2 * i₀.1 := by
          intro h; apply hi; apply Fin.ext; omega
        simp [v, hne1, hne2]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    rw [hsum] at hv
    have hj : (⟨2 * i₀.1 + 1, by omega⟩ : Fin (2 * k)) = j := by
      apply Fin.ext; simp only [i₀]; omega
    rw [hj] at hv
    exact neg_eq_zero.mp hv

private def eVec {n : ℕ} (i : Fin n) : Fin n → ℝ :=
  fun j => if j = i then 1 else 0

private lemma sum_apply_fn {ι α : Type*} (s : Finset ι) (f : ι → α → ℝ) (x : α) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Pi.add_apply, ih]

private lemma smul_sum_fn {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    (s : Finset ι) (c : ℝ) (f : ι → V) :
    c • (∑ i ∈ s, f i) = ∑ i ∈ s, c • f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, smul_add, ih]

private lemma vec_eq_sum_eVec {n : ℕ} (u : Fin n → ℝ) :
    u = ∑ i : Fin n, u i • eVec i := by
  funext j
  rw [sum_apply_fn]
  rw [Finset.sum_eq_single j]
  · simp [eVec]
  · intro i _ hij
    simp [eVec, hij.symm]
  · intro h; exact absurd (Finset.mem_univ j) h

private lemma eVec_ne_zero {n : ℕ} (i : Fin n) : eVec i ≠ 0 := by
  intro h
  have h1 : eVec i i = 0 := congrFun h i
  simp [eVec] at h1

private lemma torus_odd_degenerate :
    ∀ (k : ℕ) (ω : (Fin (2 * k + 1) → ℝ) → (Fin (2 * k + 1) → ℝ) → ℝ),
      IsCE2Cocycle (fun _ _ : Fin (2 * k + 1) → ℝ => 0) ω →
      ∃ u : Fin (2 * k + 1) → ℝ, u ≠ 0 ∧ u ∈ sympKernel ω := by
  intro k
  induction k with
  | zero =>
    intro ω hω
    refine ⟨eVec (0 : Fin 1), eVec_ne_zero _, ?_⟩
    intro v
    have hv : v = v (0 : Fin 1) • eVec (0 : Fin 1) := by
      funext j
      have hj : j = (0 : Fin 1) := Fin.ext (by omega)
      subst hj
      simp [eVec]
    rw [hv, hω.1.2.2.2, hω.2.1, mul_zero]
  | succ k ih =>
    intro ω hω
    let z0 : Fin (2 * (k + 1) + 1) := 0
    let e0 : Fin (2 * (k + 1) + 1) → ℝ := eVec z0
    by_cases h0 : ∀ j : Fin (2 * (k + 1) + 1), ω e0 (eVec j) = 0
    · refine ⟨e0, eVec_ne_zero _, ?_⟩
      intro v
      rw [vec_eq_sum_eVec v, bilinear_sum_right hω.1]
      apply Finset.sum_eq_zero
      intro j _
      rw [hω.1.2.2.2, h0 j, mul_zero]
    · push Not at h0
      obtain ⟨j₀, hj₀⟩ := h0
      have hj0_ne : j₀ ≠ z0 := by
        intro h
        apply hj₀
        rw [h]
        exact hω.2.1 e0
      have hj0_pos : 0 < j₀.1 := by
        by_contra hle
        apply hj0_ne
        apply Fin.ext
        simp only [z0, Fin.val_zero]
        omega
      let c : ℝ := ω e0 (eVec j₀)
      have hc : c ≠ 0 := hj₀
      let emb : Fin (2 * k + 1) → Fin (2 * (k + 1) + 1) :=
        fun i => if i.1 + 1 < j₀.1 then ⟨i.1 + 1, by omega⟩ else ⟨i.1 + 2, by omega⟩
      have hemb_val : ∀ i, (emb i).1 = if i.1 + 1 < j₀.1 then i.1 + 1 else i.1 + 2 := by
        intro i
        dsimp only [emb]
        split_ifs <;> rfl
      have hemb_ne0 : ∀ i, emb i ≠ z0 := by
        intro i h
        have hval := congrArg Fin.val h
        rw [hemb_val] at hval
        simp only [z0, Fin.val_zero] at hval
        split_ifs at hval
      have hemb_nej0 : ∀ i, emb i ≠ j₀ := by
        intro i h
        have hval := congrArg Fin.val h
        rw [hemb_val] at hval
        split_ifs at hval <;> omega
      have hemb_inj : Function.Injective emb := by
        intro i₁ i₂ h
        have hval := congrArg Fin.val h
        rw [hemb_val, hemb_val] at hval
        apply Fin.ext
        split_ifs at hval <;> omega
      let lift : (Fin (2 * k + 1) → ℝ) → (Fin (2 * (k + 1) + 1) → ℝ) :=
        fun u => ∑ i : Fin (2 * k + 1), u i • eVec (emb i)
      have hlift_add : ∀ u₁ u₂, lift (u₁ + u₂) = lift u₁ + lift u₂ := by
        intro u₁ u₂
        simp only [lift, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      have hlift_smul : ∀ (a : ℝ) u, lift (a • u) = a • lift u := by
        intro a u
        simp only [lift, Pi.smul_apply, smul_eq_mul, mul_smul]
        rw [← smul_sum_fn]
      have hlift_at_emb : ∀ u i, lift u (emb i) = u i := by
        intro u i
        simp only [lift]
        rw [sum_apply_fn, Finset.sum_eq_single i]
        · simp [eVec]
        · intro i' _ hi'
          have hne : emb i ≠ emb i' := fun h => hi' (hemb_inj h).symm
          simp only [Pi.smul_apply, eVec, if_neg hne, smul_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
      let P : (Fin (2 * k + 1) → ℝ) → (Fin (2 * (k + 1) + 1) → ℝ) :=
        fun u => lift u - (ω e0 (lift u) / c) • eVec j₀ + (ω (eVec j₀) (lift u) / c) • e0
      have hP_add : ∀ u₁ u₂, P (u₁ + u₂) = P u₁ + P u₂ := by
        intro u₁ u₂
        simp only [P, hlift_add, hω.1.2.2.1, add_div, add_smul]
        abel
      have hP_smul : ∀ (a : ℝ) u, P (a • u) = a • P u := by
        intro a u
        simp only [P, hlift_smul, hω.1.2.2.2, mul_div_assoc, smul_add, smul_sub, mul_smul]
      have hP_orth0 : ∀ u, ω e0 (P u) = 0 := by
        intro u
        simp only [P]
        rw [hω.1.2.2.1, bilinear_sub_right hω.1, hω.1.2.2.2, hω.1.2.2.2, hω.2.1 e0, mul_zero,
          add_zero]
        change ω e0 (lift u) - ω e0 (lift u) / c * c = 0
        rw [div_mul_cancel₀ _ hc, sub_self]
      have hP_orthj0 : ∀ u, ω (eVec j₀) (P u) = 0 := by
        intro u
        simp only [P]
        rw [hω.1.2.2.1, bilinear_sub_right hω.1, hω.1.2.2.2, hω.1.2.2.2, hω.2.1 (eVec j₀),
          mul_zero, sub_zero, alt_skew hω.1 hω.2.1 (eVec j₀) e0]
        change ω (eVec j₀) (lift u) + ω (eVec j₀) (lift u) / c * (-c) = 0
        rw [mul_neg, div_mul_cancel₀ _ hc, add_neg_cancel]
      have hP_at_emb : ∀ u i, P u (emb i) = u i := by
        intro u i
        simp only [P, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hlift_at_emb]
        have h1 : eVec j₀ (emb i) = 0 := if_neg (hemb_nej0 i)
        have h2 : e0 (emb i) = 0 := if_neg (hemb_ne0 i)
        rw [h1, h2]
        ring
      let ω' : (Fin (2 * k + 1) → ℝ) → (Fin (2 * k + 1) → ℝ) → ℝ :=
        fun u v => ω (P u) (P v)
      have hω'_bil : IsBilinear ω' := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro u₁ u₂ v; simp only [ω', hP_add, hω.1.1]
        · intro a u v; simp only [ω', hP_smul, hω.1.2.1]
        · intro u v₁ v₂; simp only [ω', hP_add, hω.1.2.2.1]
        · intro a u v; simp only [ω', hP_smul, hω.1.2.2.2]
      have hω' : IsCE2Cocycle (fun _ _ : Fin (2 * k + 1) → ℝ => 0) ω' := by
        refine ⟨hω'_bil, fun u => hω.2.1 (P u), fun u v w => ?_⟩
        simp only [bilinear_zero_left hω'_bil, add_zero]
      obtain ⟨u, hu_ne, hu_ker⟩ := ih ω' hω'
      refine ⟨P u, ?_, ?_⟩
      · intro hPu
        apply hu_ne
        funext i
        have h' := congrFun hPu (emb i)
        rw [hP_at_emb] at h'
        exact h'
      · intro y
        let v : Fin (2 * k + 1) → ℝ := fun i => y (emb i)
        let r : Fin (2 * (k + 1) + 1) → ℝ := y - P v
        have hr_eq : r = r z0 • e0 + r j₀ • eVec j₀ := by
          funext t
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          by_cases ht0 : t = z0
          · rw [ht0]
            have h1 : e0 z0 = 1 := if_pos rfl
            have h2 : eVec j₀ z0 = 0 := if_neg hj0_ne.symm
            rw [h1, h2]; ring
          · by_cases htj0 : t = j₀
            · rw [htj0]
              have h1 : e0 j₀ = 0 := if_neg hj0_ne
              have h2 : eVec j₀ j₀ = 1 := if_pos rfl
              rw [h1, h2]; ring
            · have ht_pos : 0 < t.1 := by
                by_contra hle
                apply ht0
                apply Fin.ext
                simp only [z0, Fin.val_zero]
                omega
              have hrange : ∃ i : Fin (2 * k + 1), emb i = t := by
                by_cases hlt : t.1 < j₀.1
                · refine ⟨⟨t.1 - 1, by omega⟩, ?_⟩
                  apply Fin.ext
                  rw [hemb_val]
                  dsimp only
                  split_ifs <;> omega
                · have ht_gt : j₀.1 < t.1 := by
                    have hne : t.1 ≠ j₀.1 := fun h => htj0 (Fin.ext h)
                    omega
                  refine ⟨⟨t.1 - 2, by omega⟩, ?_⟩
                  apply Fin.ext
                  rw [hemb_val]
                  dsimp only
                  split_ifs <;> omega
              obtain ⟨i, hi⟩ := hrange
              have hrt : r t = 0 := by
                rw [← hi]
                simp only [r, Pi.sub_apply, hP_at_emb, v, sub_self]
              rw [hrt]
              have h1 : e0 t = 0 := if_neg ht0
              have h2 : eVec j₀ t = 0 := if_neg htj0
              rw [h1, h2]
              ring
        have hy : y = P v + r z0 • e0 + r j₀ • eVec j₀ := by
          calc y = P v + r := by simp [r]
            _ = P v + (r z0 • e0 + r j₀ • eVec j₀) := congrArg (P v + ·) hr_eq
            _ = P v + r z0 • e0 + r j₀ • eVec j₀ := by abel
        rw [hy, hω.1.2.2.1, hω.1.2.2.1, hω.1.2.2.2, hω.1.2.2.2]
        have h1 : ω (P u) (P v) = 0 := hu_ker v
        have h2 : ω (P u) e0 = 0 := by
          rw [alt_skew hω.1 hω.2.1, hP_orth0 u, neg_zero]
        have h3 : ω (P u) (eVec j₀) = 0 := by
          rw [alt_skew hω.1 hω.2.1, hP_orthj0 u, neg_zero]
        rw [h1, h2, h3]
        ring

-- =========================================================================
-- Product realization T^{2k} x S^2
-- =========================================================================

private lemma product_torus_so3 (k : ℕ) (w : ℝ × ℝ × ℝ) (hw : w ≠ 0) :
    let ωP : ((Fin (2 * k) → ℝ) × (ℝ × ℝ × ℝ)) →
        ((Fin (2 * k) → ℝ) × (ℝ × ℝ × ℝ)) → ℝ :=
      fun a b => torusStdForm k a.1 b.1 + kksForm so3Bracket so3Dot w a.2 b.2
    IsCE2Cocycle (fun a b : (Fin (2 * k) → ℝ) × (ℝ × ℝ × ℝ) =>
        (0, so3Bracket a.2 b.2)) ωP ∧
    ∀ (z : Fin (2 * k) → ℝ) (s : ℝ × ℝ × ℝ),
      (z, s) ∈ sympKernel ωP ↔ z = 0 ∧ ∃ c : ℝ, s = c • w := by
  intro ωP
  have htor := torus_even_symplectic k
  have hkks := (kks_theorem (ℝ × ℝ × ℝ) so3Bracket so3Dot
    so3_isLieBracket so3_isAdInvariantInner).1 w
  have hcoc : IsCE2Cocycle (fun a b : (Fin (2 * k) → ℝ) × (ℝ × ℝ × ℝ) =>
      (0, so3Bracket a.2 b.2)) ωP := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro a₁ a₂ b
      simp only [ωP, Prod.fst_add, Prod.snd_add, htor.1.1.1, hkks.1.1]; ring
    · intro c a b
      simp only [ωP, Prod.smul_fst, Prod.smul_snd, htor.1.1.2.1, hkks.1.2.1]; ring
    · intro a b₁ b₂
      simp only [ωP, Prod.fst_add, Prod.snd_add, htor.1.1.2.2.1, hkks.1.2.2.1]; ring
    · intro c a b
      simp only [ωP, Prod.smul_fst, Prod.smul_snd, htor.1.1.2.2.2, hkks.1.2.2.2]; ring
    · intro a
      simp only [ωP, htor.1.2.1, hkks.2.1, add_zero]
    · intro a b c
      simp only [ωP, bilinear_zero_left htor.1.1, zero_add]
      exact hkks.2.2 a.2 b.2 c.2
  refine ⟨hcoc, ?_⟩
  intro z s
  have hsplit := (borel_chu_splitting (Fin (2 * k) → ℝ) (ℝ × ℝ × ℝ)
    so3Bracket so3_isLieBracket so3_isPerfectLie ωP hcoc).2.2 z s
  rw [hsplit]
  have hZ : z ∈ sympKernel (fun a b => ωP (a, 0) (b, 0)) ↔ z = 0 := by
    have hfun : (fun a b => ωP (a, 0) (b, 0)) = torusStdForm k := by
      funext a b
      simp only [ωP, bilinear_zero_left hkks.1, add_zero]
    rw [hfun]
    constructor
    · exact htor.2 z
    · rintro rfl b
      exact bilinear_zero_left htor.1.1 b
  have hS : s ∈ sympKernel (fun a b => ωP (0, a) (0, b)) ↔ ∃ c : ℝ, s = c • w := by
    have hfun : (fun a b => ωP (0, a) (0, b)) = kksForm so3Bracket so3Dot w := by
      funext a b
      simp only [ωP, bilinear_zero_left htor.1.1, zero_add]
    rw [hfun]
    exact (so3_orbit_dichotomy w).2.1 hw s
  rw [hZ, hS]

theorem OMA.solution : type_of% @OMA.S_mo_155086.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Z S _ _ _ _ brS hbrS hperf ω hω
    exact borel_chu_splitting Z S brS hbrS hperf ω hω
  · intro S _ _ br g hbr hg
    exact kks_theorem S br g hbr hg
  · refine ⟨⟨so3_isLieBracket, so3_isPerfectLie, so3_isAdInvariantInner⟩,
      so3_whitehead, so3_orbit_dichotomy, product_torus_so3⟩
  · exact ⟨torus_even_symplectic, torus_odd_degenerate⟩

