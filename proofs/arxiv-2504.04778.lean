import OMAStatements.S_arxiv_2504_04778

noncomputable section
namespace OMA.X_arxiv_2504_04778
open OMA.S_arxiv_2504_04778 Function Set

def mk (a b c : ℝ) : Phase →ₗ[ℝ] Phase where
  toFun p := (⟨a * p.1.re, b * p.1.im⟩, c * p.2)
  map_add' p q := by
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp <;> ring
  map_smul' r p := by
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp <;> ring

theorem mk_apply (a b c : ℝ) (p : Phase) :
    mk a b c p = (⟨a * p.1.re, b * p.1.im⟩, c * p.2) := rfl

theorem mk_fix (a b c : ℝ) (ha : a ≠ 1) (hb : b ≠ 1) (hc : c ≠ 1) (p : Phase) :
    mk a b c p = p ↔ p = 0 := by
  constructor
  · intro hp
    have h1 := congrArg (fun q : Phase => q.1.re) hp
    have h2 := congrArg (fun q : Phase => q.1.im) hp
    have h3 := congrArg (fun q : Phase => q.2) hp
    simp only [mk_apply] at h1 h2 h3
    have e1 : (a - 1) * p.1.re = 0 := by rw [sub_mul, h1, one_mul, sub_self]
    have e2 : (b - 1) * p.1.im = 0 := by rw [sub_mul, h2, one_mul, sub_self]
    have e3 : (c - 1) * p.2 = 0 := by rw [sub_mul, h3, one_mul, sub_self]
    rcases mul_eq_zero.1 e1 with h | h
    · exact absurd (sub_eq_zero.1 h) ha
    rcases mul_eq_zero.1 e2 with h' | h'
    · exact absurd (sub_eq_zero.1 h') hb
    rcases mul_eq_zero.1 e3 with h'' | h''
    · exact absurd (sub_eq_zero.1 h'') hc
    exact Prod.ext (Complex.ext h h') h''
  · rintro rfl
    exact map_zero _

def D : Phase →ₗ[ℝ] Phase := mk (1/2) (1/2) (1/2)
def A : Phase →ₗ[ℝ] Phase := mk (-1) (-1) (1/2)
def B : Phase →ₗ[ℝ] Phase := mk (-1) (-1) 2
def C : Phase →ₗ[ℝ] Phase := mk (-1) (-1) (-2)
def E : Phase →ₗ[ℝ] Phase := mk (-1) (-1/2) (-1/2)

def T (p : Phase) : Phase :=
  if ‖p‖ < 1/2 then D p else if p.2 < -3/8 then C p else if p.2 < 0 then B p
  else if p.2 ≤ 3/2 * |p.1.im| ∧ 0 < p.2 then E p else A p

def pt (s y t : ℝ) : Phase := (⟨s, s * y⟩, t)

def h (n : ℕ) : ℝ := (1/2) ^ n
def sg (n : ℕ) : ℝ := (-1) ^ (n + 1)

theorem h_pos (n : ℕ) : 0 < h n := by unfold h; positivity
theorem h_succ (n : ℕ) : h (n + 1) = h n / 2 := by unfold h; rw [pow_succ]; ring
theorem h_zero : h 0 = 1 := by simp [h]
theorem h_one : h 1 = 1/2 := by simp [h]
theorem h_anti {m n : ℕ} (hmn : m ≤ n) : h n ≤ h m :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn
theorem h_lt2 {m n : ℕ} (hmn : m < n) : 2 * h n ≤ h m := by
  have := h_anti (Nat.succ_le_of_lt hmn); rw [h_succ] at this; linarith
theorem h_le_one (n : ℕ) : h n ≤ 1 := by rw [← h_zero]; exact h_anti (Nat.zero_le _)
theorem sg_succ (n : ℕ) : sg (n + 1) = - sg n := by unfold sg; rw [pow_succ]; ring
theorem sg_abs (n : ℕ) : |sg n| = 1 := by unfold sg; simp
theorem sg_zero : sg 0 = -1 := by simp [sg]
theorem sg_one : sg 1 = 1 := by norm_num [sg]
theorem sg_cases (n : ℕ) : sg n = 1 ∨ sg n = -1 := by
  unfold sg; rcases neg_one_pow_eq_or ℝ (n+1) with h | h <;> simp [h]

theorem norm_pt (s y t : ℝ) (hs : |s| = 1) : 1/2 ≤ ‖pt s y t‖ := by
  have h1 : |(pt s y t).1.re| ≤ ‖(pt s y t).1‖ := Complex.abs_re_le_norm _
  have h2 := norm_fst_le (pt s y t)
  simp only [pt] at h1 h2 ⊢
  rw [hs] at h1; linarith

theorem T_A (s y t : ℝ) (hs : |s| = 1) (h0 : 0 ≤ t) (h1 : ¬ (t ≤ 3/2 * |s * y| ∧ 0 < t)) :
    T (pt s y t) = pt (-s) y (t/2) := by
  have hn := norm_pt s y t hs
  unfold T
  rw [if_neg (by linarith), if_neg (by simp [pt]; linarith), if_neg (by simp [pt]; linarith),
    if_neg (by simpa [pt] using h1)]
  simp only [A, mk_apply, pt]; refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp <;> ring

theorem T_B (s y t : ℝ) (hs : |s| = 1) (h0 : -3/8 ≤ t) (h1 : t < 0) :
    T (pt s y t) = pt (-s) y (2*t) := by
  have hn := norm_pt s y t hs
  unfold T
  rw [if_neg (by linarith), if_neg (by simp [pt]; linarith), if_pos (by simp [pt]; linarith)]
  simp only [B, mk_apply, pt]; refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp <;> ring

theorem T_C (s y t : ℝ) (hs : |s| = 1) (h1 : t < -3/8) :
    T (pt s y t) = pt (-s) y (-2*t) := by
  have hn := norm_pt s y t hs
  unfold T
  rw [if_neg (by linarith), if_pos (by simp [pt]; linarith)]
  simp only [C, mk_apply, pt]; refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp <;> ring

theorem T_E (s y t : ℝ) (hs : |s| = 1) (h0 : 0 < t) (h1 : t ≤ 3/2 * |s * y|) :
    T (pt s y t) = pt (-s) (y/2) (-t/2) := by
  have hn := norm_pt s y t hs
  unfold T
  rw [if_neg (by linarith), if_neg (by simp [pt]; linarith), if_neg (by simp [pt]; linarith),
    if_pos (by simp only [pt]; exact ⟨h1, h0⟩)]
  simp only [E, mk_apply, pt]; refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp <;> ring


-- orbit step lemmas
theorem stA {m i : ℕ} (hi : i < m) :
    T (pt (sg i) (h m) (h i)) = pt (sg (i+1)) (h m) (h (i+1)) := by
  have h2 := h_lt2 hi
  have hp := h_pos m
  rw [T_A _ _ _ (sg_abs i) (h_pos i).le, sg_succ, h_succ]
  rw [abs_mul, sg_abs, one_mul, abs_of_pos hp]
  intro ⟨h3, _⟩; linarith

theorem stE (m : ℕ) :
    T (pt (sg m) (h m) (h m)) = pt (sg (m+1)) (h (m+1)) (-(h (m+1))) := by
  have hp := h_pos m
  rw [T_E _ _ _ (sg_abs m) hp, sg_succ, h_succ]
  · ring_nf
  · rw [abs_mul, sg_abs, one_mul, abs_of_pos hp]; linarith

theorem stC (y : ℝ) : T (pt (sg 1) y (-(h 1))) = pt (sg 0) y (h 0) := by
  rw [T_C _ _ _ (sg_abs 1) (by rw [h_one]; norm_num), sg_one, sg_zero, h_one, h_zero]
  norm_num

theorem stB (y : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    T (pt (sg (j+1)) y (-(h (j+1)))) = pt (sg j) y (-(h j)) := by
  have : h (j+1) ≤ 1/4 := by
    have := h_anti (show 2 ≤ j + 1 by omega); simp [h] at this ⊢; norm_num at this ⊢; linarith
  have hp := h_pos (j+1)
  rw [T_B _ _ _ (sg_abs _) (by linarith) (by linarith), sg_succ, h_succ, neg_neg]
  congr 1; ring

-- lap structure
def Lp (m : ℕ) : Phase := pt (sg m) (h m) (-(h m))

theorem negPhase (m : ℕ) : ∀ d i : ℕ, 1 ≤ i → i + d ≤ m →
    T^[d] (pt (sg (i+d)) (h m) (-(h (i+d)))) = pt (sg i) (h m) (-(h i)) := by
  intro d
  induction d with
  | zero => intro i _ _; rfl
  | succ d ih =>
    intro i hi hm
    rw [iterate_succ_apply']
    have := ih (i+1) (by omega) (by omega)
    rw [show i + 1 + d = i + (d + 1) by omega] at this
    rw [this, stB _ hi]

theorem posPhase (m : ℕ) : ∀ d i : ℕ, i + d ≤ m →
    T^[d] (pt (sg i) (h m) (h i)) = pt (sg (i+d)) (h m) (h (i+d)) := by
  intro d
  induction d with
  | zero => intro i _; rfl
  | succ d ih =>
    intro i hm
    rw [iterate_succ_apply, stA (by omega), ih (i+1) (by omega)]
    rw [show i + 1 + d = i + (d + 1) by omega]

theorem lapNeg {m i : ℕ} (hi : 1 ≤ i) (hm : i ≤ m) :
    T^[m - i] (Lp m) = pt (sg i) (h m) (-(h i)) := by
  have := negPhase m (m - i) i hi (by omega)
  rw [show i + (m - i) = m by omega] at this
  exact this

theorem lapPos {m i : ℕ} (hm1 : 1 ≤ m) (hi : i ≤ m) :
    T^[m + i] (Lp m) = pt (sg i) (h m) (h i) := by
  rw [show m + i = i + 1 + (m - 1) by omega, iterate_add_apply, iterate_succ_apply,
    lapNeg (le_refl 1) hm1, stC, posPhase m i 0 (by omega), zero_add]

theorem lapNext {m : ℕ} (hm1 : 1 ≤ m) : T^[2*m+1] (Lp m) = Lp (m+1) := by
  rw [iterate_succ_apply', show 2 * m = m + m by ring, lapPos hm1 (le_refl m), stE]
  rfl

def a0 : Phase := Lp 1

theorem orbitL : ∀ m : ℕ, ∃ k ≥ m, T^[k] a0 = Lp (m+1) := by
  intro m
  induction m with
  | zero => exact ⟨0, le_refl _, rfl⟩
  | succ m ih =>
    obtain ⟨k, hk, hk'⟩ := ih
    refine ⟨2*(m+1)+1 + k, by omega, ?_⟩
    rw [iterate_add_apply, hk', lapNext (by omega)]


-- forward invariant tail sets
def Tv (i : ℕ) (t : ℝ) : Prop := t = h i ∨ (1 ≤ i ∧ t = -(h i))

def G (M : ℕ) : Set Phase :=
  {q | ∃ m ≥ M, ∃ i ≤ m, ∃ t, Tv i t ∧ q = pt (sg i) (h m) t}

theorem G_inv (M : ℕ) : ∀ q ∈ G M, T q ∈ G M := by
  rintro q ⟨m, hm, i, hi, t, ht, rfl⟩
  rcases ht with rfl | ⟨hi1, rfl⟩
  · rcases Nat.lt_or_ge i m with hlt | hge
    · rw [stA hlt]; exact ⟨m, hm, i+1, hlt, _, Or.inl rfl, rfl⟩
    · have : i = m := le_antisymm hi hge
      subst this
      rw [stE]; exact ⟨i+1, by omega, i+1, le_refl _, _, Or.inr ⟨by omega, rfl⟩, rfl⟩
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj
      rw [stC]; exact ⟨m, hm, 0, by omega, _, Or.inl rfl, rfl⟩
    · rw [stB _ hj]; exact ⟨m, hm, j, by omega, _, Or.inr ⟨hj, rfl⟩, rfl⟩

theorem G_iter (M : ℕ) (q : Phase) (hq : q ∈ G M) : ∀ n, T^[n] q ∈ G M := by
  intro n
  induction n with
  | zero => exact hq
  | succ n ih => rw [iterate_succ_apply']; exact G_inv M _ ih

theorem eventually_G (M : ℕ) : ∃ K, ∀ k ≥ K, T^[k] a0 ∈ G M := by
  obtain ⟨K, _, hK⟩ := orbitL M
  refine ⟨K, fun k hk => ?_⟩
  rw [show k = (k - K) + K by omega, iterate_add_apply, hK]
  apply G_iter
  exact ⟨M+1, by omega, M+1, le_refl _, _, Or.inr ⟨by omega, rfl⟩, rfl⟩

-- the limit set
def R (s t : ℝ) : Prop := (t = 0 ∧ (s = 1 ∨ s = -1)) ∨ ∃ i, s = sg i ∧ Tv i t

def Om : Set Phase := {p | ∃ s t, R s t ∧ p = pt s 0 t}

theorem comps {q p : Phase} {ε : ℝ} (hd : dist q p < ε) :
    |q.1.re - p.1.re| < ε ∧ |q.1.im - p.1.im| < ε ∧ |q.2 - p.2| < ε := by
  rw [Prod.dist_eq, max_lt_iff, Complex.dist_eq, Real.dist_eq] at hd
  have h1 := Complex.abs_re_le_norm (q.1 - p.1)
  have h2 := Complex.abs_im_le_norm (q.1 - p.1)
  simp only [Complex.sub_re, Complex.sub_im] at h1 h2
  exact ⟨by linarith, by linarith, hd.2⟩

theorem dist_pt (s y t : ℝ) : dist (pt s y t) (pt s 0 t) ≤ |y| * |s| := by
  rw [Prod.dist_eq, Complex.dist_eq]
  simp only [pt, dist_self, mul_zero]
  have := Complex.norm_le_abs_re_add_abs_im (⟨s, s * y⟩ - ⟨s, 0⟩ : ℂ)
  simp only [Complex.sub_re, Complex.sub_im, sub_self, abs_zero, zero_add,
    sub_zero, abs_mul] at this
  exact max_le (by rw [mul_comm |y|]; exact this) (by positivity)

theorem pm_one {x : ℝ} (hx : ∀ ε > 0, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ |s - x| < ε) :
    x = 1 ∨ x = -1 := by
  by_contra hne
  push Not at hne
  have h1 : 0 < |x - 1| := abs_pos.2 (sub_ne_zero.2 hne.1)
  have h2 : 0 < |x + 1| := abs_pos.2 (by intro h; apply hne.2; linarith)
  obtain ⟨s, hs, hsx⟩ := hx (min |x - 1| |x + 1|) (lt_min h1 h2)
  rcases hs with rfl | rfl
  · have := min_le_left |x - 1| |x + 1|
    rw [abs_sub_comm] at hsx; linarith
  · have := min_le_right |x - 1| |x + 1|
    rw [show (-1 : ℝ) - x = -(x + 1) by ring, abs_neg] at hsx; linarith

theorem Tv_ne (i : ℕ) (t : ℝ) (ht : Tv i t) : 0 < |t| ∧ |t| = h i := by
  have := h_pos i
  rcases ht with rfl | ⟨_, rfl⟩
  · rw [abs_of_pos this]; exact ⟨this, rfl⟩
  · rw [abs_neg, abs_of_pos this]; exact ⟨this, rfl⟩

theorem key {i j : ℕ} {t t' τ : ℝ} (ht : Tv i t) (ht' : Tv j t')
    (h1 : |t - τ| < |τ| / 4) (h2 : |t' - τ| < |τ| / 4) : i = j ∧ t = t' := by
  have hi := h_pos i
  have hj := h_pos j
  have hij : i = j := by
    rcases lt_trichotomy i j with hlt | heq | hgt
    · have := h_lt2 hlt
      exfalso
      rcases ht with rfl | ⟨_, rfl⟩ <;> rcases ht' with rfl | ⟨_, rfl⟩ <;>
        rcases abs_lt.1 h1 with ⟨a1, a2⟩ <;> rcases abs_lt.1 h2 with ⟨b1, b2⟩ <;>
        rcases abs_cases τ with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> rw [c1] at a1 a2 b1 b2 <;> linarith
    · exact heq
    · have := h_lt2 hgt
      exfalso
      rcases ht with rfl | ⟨_, rfl⟩ <;> rcases ht' with rfl | ⟨_, rfl⟩ <;>
        rcases abs_lt.1 h1 with ⟨a1, a2⟩ <;> rcases abs_lt.1 h2 with ⟨b1, b2⟩ <;>
        rcases abs_cases τ with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> rw [c1] at a1 a2 b1 b2 <;> linarith
  subst hij
  refine ⟨rfl, ?_⟩
  rcases ht with rfl | ⟨_, rfl⟩ <;> rcases ht' with rfl | ⟨_, rfl⟩
  · rfl
  · rcases abs_lt.1 h1 with ⟨a1, a2⟩; rcases abs_lt.1 h2 with ⟨b1, b2⟩
    rcases abs_cases τ with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> rw [c1] at a1 a2 b1 b2 <;> linarith
  · rcases abs_lt.1 h1 with ⟨a1, a2⟩; rcases abs_lt.1 h2 with ⟨b1, b2⟩
    rcases abs_cases τ with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> rw [c1] at a1 a2 b1 b2 <;> linarith
  · rfl

theorem closedR {x τ : ℝ}
    (hx : ∀ ε > 0, ∃ i t, Tv i t ∧ |sg i - x| < ε ∧ |t - τ| < ε) : R x τ := by
  by_cases hτ : τ = 0
  · left
    refine ⟨hτ, pm_one fun ε hε => ?_⟩
    obtain ⟨i, t, _, h1, _⟩ := hx ε hε
    exact ⟨sg i, sg_cases i, h1⟩
  · right
    have hτp : 0 < |τ| / 4 := by have := abs_pos.2 hτ; linarith
    obtain ⟨i0, t0, ht0, _, h0⟩ := hx _ hτp
    refine ⟨i0, ?_, ?_⟩
    · by_contra hne
      have hp : 0 < |sg i0 - x| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hne))
      obtain ⟨i, t, ht, h1, h2⟩ := hx (min (|τ|/4) |sg i0 - x|) (lt_min hτp hp)
      obtain ⟨rfl, -⟩ := key ht ht0 (lt_of_lt_of_le h2 (min_le_left _ _)) h0
      have := min_le_right (|τ|/4) |sg i - x|
      linarith
    · have : τ = t0 := by
        by_contra hne
        have hp : 0 < |t0 - τ| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hne))
        obtain ⟨i, t, ht, _, h2⟩ := hx (min (|τ|/4) |t0 - τ|) (lt_min hτp hp)
        obtain ⟨-, rfl⟩ := key ht ht0 (lt_of_lt_of_le h2 (min_le_left _ _)) h0
        have := min_le_right (|τ|/4) |t - τ|
        linarith
      rw [this]; exact ht0


theorem TA0 (s t : ℝ) (hs : |s| = 1) (ht : 0 ≤ t) : T (pt s 0 t) = pt (-s) 0 (t/2) :=
  T_A s 0 t hs ht (by simp only [mul_zero, abs_zero]; intro ⟨h1, h2⟩; linarith)

theorem dist_lt {s y t t' ε : ℝ} (hs : |s| = 1) (hy : |y| < ε) (ht : |t - t'| < ε) :
    dist (pt s y t) (pt s 0 t') < ε := by
  rw [Prod.dist_eq, Complex.dist_eq, Real.dist_eq, max_lt_iff]
  refine ⟨?_, ht⟩
  have := Complex.norm_le_abs_re_add_abs_im (⟨s, s * y⟩ - ⟨s, s * 0⟩ : ℂ)
  simp only [Complex.sub_re, Complex.sub_im, sub_self, abs_zero, zero_add, mul_zero,
    sub_zero, abs_mul, hs, one_mul] at this
  simp only [pt, mul_zero]
  linarith

theorem Omega_sub : Omega T a0 ⊆ Om := by
  intro p hp
  have approx : ∀ ε > 0, ∀ M, ∃ m ≥ M, ∃ i t, Tv i t ∧ dist (pt (sg i) (h m) t) p < ε := by
    intro ε hε M
    obtain ⟨K, hK⟩ := eventually_G M
    obtain ⟨k, hk, hd⟩ := hp ε hε K
    obtain ⟨m, hm, i, _, t, ht, he⟩ := hK k hk
    rw [he] at hd
    exact ⟨m, hm, i, t, ht, hd⟩
  have him : p.1.im = 0 := by
    by_contra hne
    have hc : 0 < |p.1.im| := abs_pos.2 hne
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (half_pos hc) (by norm_num : (1/2 : ℝ) < 1)
    obtain ⟨m, hm, i, t, _, hd⟩ := approx _ (half_pos hc) M
    have h2 := (comps hd).2.1
    simp only [pt] at h2
    have h3 : |sg i * h m| ≤ h M := by
      rw [abs_mul, sg_abs, one_mul, abs_of_pos (h_pos m)]; exact h_anti hm
    have h4 := abs_sub_abs_le_abs_sub (p.1.im) (sg i * h m)
    rw [abs_sub_comm] at h4
    have : h M < |p.1.im| / 2 := hM
    linarith
  have hR : R p.1.re p.2 := closedR fun ε hε => by
    obtain ⟨m, _, i, t, ht, hd⟩ := approx ε hε 0
    have hc := comps hd
    exact ⟨i, t, ht, hc.1, hc.2.2⟩
  refine ⟨p.1.re, p.2, hR, Prod.ext (Complex.ext rfl ?_) rfl⟩
  simp [pt, him]

theorem sg_odd (K : ℕ) : sg (2*K+1) = 1 := by
  unfold sg; rw [show 2*K+1+1 = 2*(K+1) by ring, pow_mul]; norm_num

theorem Om_sub : Om ⊆ Omega T a0 := by
  rintro p ⟨s, t, hR, rfl⟩ ε hε N
  obtain ⟨M0, hM0⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1/2 : ℝ) < 1)
  have hsm : ∀ m ≥ M0, |h m| < ε := fun m hm => by
    rw [abs_of_pos (h_pos m)]; exact lt_of_le_of_lt (h_anti hm) hM0
  rcases hR with ⟨rfl, hs⟩ | ⟨i, rfl, ht⟩
  · have hm : ∃ m, 1 ≤ m ∧ N + M0 + 1 ≤ m ∧ sg m = s := by
      rcases hs with rfl | rfl
      · exact ⟨2*(N+M0)+1, by omega, by omega, sg_odd _⟩
      · exact ⟨2*(N+M0)+1+1, by omega, by omega, by rw [sg_succ, sg_odd]⟩
    obtain ⟨m, hm1, hm2, hsg⟩ := hm
    obtain ⟨k, hk, hk'⟩ := orbitL (m - 1)
    rw [show m - 1 + 1 = m by omega] at hk'
    refine ⟨k, by omega, ?_⟩
    rw [hk', Lp, hsg]
    have := hsm m (by omega)
    refine dist_lt (by rw [← hsg]; exact sg_abs m) this ?_
    rw [sub_zero, abs_neg]; exact this
  · set m := N + M0 + i + 1 with hmdef
    obtain ⟨k, hk, hk'⟩ := orbitL (N + M0 + i)
    have hsm' := hsm m (by omega)
    rcases ht with rfl | ⟨hi, rfl⟩
    · refine ⟨m + i + k, by omega, ?_⟩
      rw [iterate_add_apply, hk', lapPos (by omega) (by omega)]
      exact dist_lt (sg_abs i) hsm' (by rw [sub_self, abs_zero]; exact hε)
    · refine ⟨m - i + k, by omega, ?_⟩
      rw [iterate_add_apply, hk', lapNeg hi (by omega)]
      exact dist_lt (sg_abs i) hsm' (by rw [sub_self, abs_zero]; exact hε)

theorem Omega_eq : Omega T a0 = Om := subset_antisymm Omega_sub Om_sub

theorem R_bd {s t : ℝ} (hR : R s t) : |s| = 1 ∧ |t| ≤ 1 := by
  rcases hR with ⟨rfl, rfl | rfl⟩ | ⟨i, rfl, ht⟩
  · norm_num
  · norm_num
  · exact ⟨sg_abs i, by rw [(Tv_ne i t ht).2]; exact h_le_one i⟩

def p0 : Phase := pt (sg 0) 0 (h 0)

theorem p0_mem : p0 ∈ Om := ⟨_, _, Or.inr ⟨0, rfl, Or.inl rfl⟩, rfl⟩

theorem isol (b : Phase) (hb : b ∈ Om) (hd : dist b p0 < 1/4) : b = p0 := by
  obtain ⟨s, t, hR, rfl⟩ := hb
  have hc := comps hd
  simp only [p0, pt, sg_zero, h_zero] at hc
  have h2 := abs_lt.1 hc.2.2
  rcases hR with ⟨rfl, _⟩ | ⟨i, rfl, ht⟩
  · linarith
  · rcases ht with rfl | ⟨_, rfl⟩
    · rcases Nat.eq_zero_or_pos i with rfl | hi
      · rfl
      · have := h_anti hi; rw [h_one] at this; linarith
    · have := h_pos i; linarith

theorem orbit_p0 : ∀ k, T^[k] p0 = pt (sg k) 0 (h k) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', ih, TA0 _ _ (sg_abs k) (h_pos k).le, sg_succ, h_succ]


theorem fin_sel (p : Phase) : ∃ i : Fin 5, T p = (![D, A, B, C, E] : Fin 5 → Phase →ₗ[ℝ] Phase) i p := by
  unfold T
  split_ifs
  exacts [⟨0, rfl⟩, ⟨3, rfl⟩, ⟨2, rfl⟩, ⟨4, rfl⟩, ⟨1, rfl⟩]

theorem fin_fix (i : Fin 5) (p : Phase) :
    (![D, A, B, C, E] : Fin 5 → Phase →ₗ[ℝ] Phase) i p = p ↔ p = 0 := by
  fin_cases i
  all_goals exact mk_fix _ _ _ (by norm_num) (by norm_num) (by norm_num) p

theorem not_cont : ¬ Continuous T := by
  intro hc
  have heq : EqOn T D (Metric.ball 0 (1/2)) := fun p hp => by
    unfold T; rw [if_pos (mem_ball_zero_iff.1 hp)]
  have h2 := heq.closure hc (LinearMap.continuous_of_finiteDimensional D)
  rw [closure_ball _ (by norm_num)] at h2
  have hn : ‖((((1/2 : ℝ) : ℂ), (0 : ℝ)) : Phase)‖ = 1/2 := by
    rw [Prod.norm_def]; simp [Complex.norm_real]
  have h3 := h2 (mem_closedBall_zero_iff.2 hn.le)
  unfold T at h3
  rw [if_neg (by rw [hn]; norm_num), if_neg (by norm_num), if_neg (by norm_num),
    if_neg (by norm_num)] at h3
  have h4 := congrArg (fun q : Phase => q.1.re) h3
  simp only [A, D, mk_apply] at h4
  norm_num at h4

theorem X_main : ∃ (T : Phase → Phase) (a : Phase),
    Admissible T ∧ HyperbolicSink T ∧
    Bornology.IsBounded (Omega T a) ∧ (0 : Phase) ∉ Omega T a ∧
    T '' Omega T a = Omega T a ∧ ¬ DenseCycles T (Omega T a) ∧
    ¬ Sensitive T (Omega T a) := by
  refine ⟨T, a0, ⟨⟨5, ![D, A, B, C, E], fin_fix, fin_sel⟩, not_cont⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨1/2, by norm_num, 1/2, ⟨by norm_num, by norm_num⟩, fun p hp => ?_⟩
    unfold T; rw [if_pos hp]
    simp only [D, mk_apply]
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp
  · rw [Omega_eq]
    refine (Metric.isBounded_closedBall (x := (0 : Phase)) (r := 2)).subset ?_
    rintro p ⟨s, t, hR, rfl⟩
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    obtain ⟨hs, ht⟩ := R_bd hR
    have := Complex.norm_le_abs_re_add_abs_im (pt s 0 t).1
    simp only [pt, mul_zero, abs_zero, add_zero, hs] at this ⊢
    rw [Real.norm_eq_abs]
    exact max_le (by linarith) (by linarith)
  · rw [Omega_eq]
    rintro ⟨s, t, hR, he⟩
    have h0 : (0 : Phase).1.re = (pt s 0 t).1.re := congrArg (fun q : Phase => q.1.re) he
    have h1 := (R_bd hR).1
    simp only [pt, Prod.fst_zero, Complex.zero_re] at h0
    rw [← h0, abs_zero] at h1
    norm_num at h1
  · rw [Omega_eq]
    ext p
    constructor
    · rintro ⟨q, ⟨s, t, hR, rfl⟩, rfl⟩
      rcases hR with ⟨rfl, hs⟩ | ⟨i, rfl, ht⟩
      · rw [TA0 _ _ (by rcases hs with rfl | rfl <;> norm_num) (le_refl 0)]
        exact ⟨-s, 0/2, Or.inl ⟨by norm_num, by rcases hs with rfl | rfl <;> norm_num⟩, rfl⟩
      · rcases ht with rfl | ⟨hi, rfl⟩
        · rw [TA0 _ _ (sg_abs i) (h_pos i).le, ← sg_succ, ← h_succ]
          exact ⟨_, _, Or.inr ⟨i+1, rfl, Or.inl rfl⟩, rfl⟩
        · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          rcases Nat.eq_zero_or_pos j with rfl | hj
          · rw [stC]; exact ⟨_, _, Or.inr ⟨0, rfl, Or.inl rfl⟩, rfl⟩
          · rw [stB _ hj]; exact ⟨_, _, Or.inr ⟨j, rfl, Or.inr ⟨hj, rfl⟩⟩, rfl⟩
    · rintro ⟨s, t, hR, rfl⟩
      rcases hR with ⟨rfl, hs⟩ | ⟨i, rfl, ht⟩
      · refine ⟨pt (-s) 0 0, ⟨-s, 0, Or.inl ⟨rfl, by rcases hs with rfl | rfl <;> norm_num⟩, rfl⟩, ?_⟩
        rw [TA0 _ _ (by rcases hs with rfl | rfl <;> norm_num) (le_refl 0), neg_neg, zero_div]
      · rcases ht with rfl | ⟨hi, rfl⟩
        · rcases Nat.eq_zero_or_pos i with rfl | hi
          · exact ⟨_, ⟨_, _, Or.inr ⟨1, rfl, Or.inr ⟨le_refl 1, rfl⟩⟩, rfl⟩, stC 0⟩
          · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
            refine ⟨_, ⟨_, _, Or.inr ⟨j, rfl, Or.inl rfl⟩, rfl⟩, ?_⟩
            rw [TA0 _ _ (sg_abs j) (h_pos j).le, ← sg_succ, ← h_succ]
        · exact ⟨_, ⟨_, _, Or.inr ⟨i+1, rfl, Or.inr ⟨by omega, rfl⟩⟩, rfl⟩, stB 0 hi⟩
  · rw [Omega_eq]
    intro hd
    have := hd p0_mem
    rw [Metric.mem_closure_iff] at this
    obtain ⟨b, ⟨hbΩ, k, hk, hper⟩, hdist⟩ := this (1/4) (by norm_num)
    rw [dist_comm] at hdist
    have hb := isol b hbΩ hdist
    subst hb
    rw [orbit_p0] at hper
    have h5 := congrArg Prod.snd hper
    simp only [p0, pt, h_zero] at h5
    have := h_anti hk; rw [h_one] at this; linarith
  · rw [Omega_eq]
    rintro ⟨δ, hδ, hs⟩
    obtain ⟨q, hq, hqd, k, hk⟩ := hs p0 p0_mem (1/4) (by norm_num)
    have := isol q hq hqd
    subst this
    rw [dist_self] at hk
    linarith

end OMA.X_arxiv_2504_04778

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_04778.main := OMA.X_arxiv_2504_04778.X_main
