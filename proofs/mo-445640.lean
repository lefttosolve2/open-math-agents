import OMAStatements.S_mo_445640

namespace OMA.S_mo_445640

section

/-! ### Part 1: Self-Contained Commutative Ring Power & List-Sum Helpers -/

local instance {R : Type} [CommRing R] : Std.Associative (α := R) (· * ·) := ⟨mul_assoc⟩
local instance {R : Type} [CommRing R] : Std.Commutative (α := R) (· * ·) := ⟨mul_comm⟩
local instance {R : Type} [CommRing R] : Std.Associative (α := R) (· + ·) := ⟨add_assoc⟩
local instance {R : Type} [CommRing R] : Std.Commutative (α := R) (· + ·) := ⟨add_comm⟩

private lemma mul_left_comm {R : Type} [CommRing R] (a b c : R) :
    a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]

private lemma mul_right_comm {R : Type} [CommRing R] (a b c : R) :
    a * b * c = a * c * b := by
  rw [mul_assoc, mul_comm b c, ← mul_assoc]

private lemma add_left_comm {R : Type} [CommRing R] (a b c : R) :
    a + (b + c) = b + (a + c) := by
  rw [← add_assoc, add_comm a b, add_assoc]

private lemma pow_zero_r {R : Type} [CommRing R] (a : R) : a ^ (0 : ℕ) = 1 :=
  pow_zero a

private lemma pow_succ_r {R : Type} [CommRing R] (a : R) (n : ℕ) : a ^ (n + 1) = a ^ n * a :=
  pow_succ a n

private lemma pow_one_r {R : Type} [CommRing R] (a : R) : a ^ (1 : ℕ) = a := by
  rw [pow_succ_r, pow_zero_r, one_mul]

private lemma pow_add_r {R : Type} [CommRing R] (a : R) (m n : ℕ) :
    a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, pow_zero_r, mul_one]
  | succ n ih => rw [← Nat.add_assoc, pow_succ_r, ih, pow_succ_r, mul_assoc]

private lemma pow_mul_r {R : Type} [CommRing R] (a : R) (m n : ℕ) :
    a ^ (m * n) = (a ^ m) ^ n := by
  induction n with
  | zero => rw [Nat.mul_zero, pow_zero_r, pow_zero_r]
  | succ n ih => rw [Nat.mul_succ, pow_add_r, ih, pow_succ_r]

private lemma mul_pow_r {R : Type} [CommRing R] (a b : R) (n : ℕ) :
    (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => rw [pow_zero_r, pow_zero_r, pow_zero_r, mul_one]
  | succ n ih =>
    rw [pow_succ_r, ih, pow_succ_r, pow_succ_r]
    rw [mul_assoc, ← mul_assoc (b ^ n) a b, mul_comm (b ^ n) a, mul_assoc, ← mul_assoc]

private lemma zero_pow_succ_r {R : Type} [CommRing R] (n : ℕ) : (0 : R) ^ (n + 1) = 0 := by
  rw [pow_succ_r, mul_zero]

private lemma one_pow_r {R : Type} [CommRing R] (n : ℕ) : (1 : R) ^ n = 1 := by
  induction n with
  | zero => exact pow_zero_r 1
  | succ n ih => rw [pow_succ_r, ih, mul_one]

private lemma sub_self_r {R : Type} [CommRing R] (a : R) : a - a = 0 := by
  rw [sub_eq_add_neg, add_neg_cancel]

private lemma neg_sub_r {R : Type} [CommRing R] (a b : R) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, sub_eq_add_neg, neg_add_rev, neg_neg]

private lemma mul_sub_r {R : Type} [CommRing R] (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, mul_add, mul_neg, ← sub_eq_add_neg]

private lemma sub_mul_r {R : Type} [CommRing R] (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, add_mul, neg_mul, ← sub_eq_add_neg]

private lemma sub_eq_zero_of_eq_r {R : Type} [CommRing R] {a b : R} (h : a = b) : a - b = 0 := by
  rw [h, sub_self_r]

private lemma mul_listSum_zipWith {R : Type} [CommRing R] (r : R) (cs fs : List R) :
    listSum (List.zipWith (· * ·) (cs.map (r * ·)) fs) =
    r * listSum (List.zipWith (· * ·) cs fs) := by
  induction cs generalizing fs with
  | nil => simp [listSum]
  | cons c cs ih =>
    cases fs with
    | nil => simp [listSum]
    | cons f fs =>
      simp only [List.map_cons, List.zipWith_cons_cons, listSum]
      rw [ih fs, mul_add, mul_assoc]

/-! ### Part 2: Distinguished-Open Preorder & Zariski Cover Algebra -/

private lemma distLe_refl {R : Type} [CommRing R] (f : R) : DistLe f f :=
  ⟨1, 1, by rw [pow_one_r, one_mul]⟩

private lemma distLe_trans {R : Type} [CommRing R] {h g f : R}
    (hg : DistLe h g) (gf : DistLe g f) : DistLe h f := by
  rcases hg with ⟨k₁, c₁, h1⟩
  rcases gf with ⟨k₂, c₂, h2⟩
  refine ⟨k₁ * k₂, c₁ ^ k₂ * c₂, ?_⟩
  rw [pow_mul_r, h1, mul_pow_r, h2, mul_assoc]

private lemma distLe_mul_left {R : Type} [CommRing R] (h f : R) : DistLe (h * f) h :=
  ⟨1, f, by rw [pow_one_r, mul_comm]⟩

private lemma distLe_mul_right {R : Type} [CommRing R] (h f : R) : DistLe (h * f) f :=
  ⟨1, h, by rw [pow_one_r]⟩

private lemma distLe_mul_assoc_left {R : Type} [CommRing R] (h f g : R) :
    DistLe (h * (f * g)) (h * f) :=
  ⟨1, g, by rw [pow_one_r, mul_comm g (h * f), mul_assoc]⟩

private lemma distLe_mul_assoc_right {R : Type} [CommRing R] (h f g : R) :
    DistLe (h * (f * g)) (h * g) :=
  ⟨1, f, by rw [pow_one_r, mul_comm f (h * g), mul_assoc, mul_comm g f]⟩

private lemma distLe_mul_compat_clean {R : Type} [CommRing R] {a b : R} (c : R) (hab : DistLe a b) :
    DistLe (a * c) (b * c) := by
  rcases hab with ⟨k, d, h⟩
  refine ⟨k + 1, a * d * c ^ k, ?_⟩
  rw [mul_pow_r, pow_succ_r, h, pow_succ_r]; ac_rfl

private lemma zariskiCover_pullback {R : Type} [CommRing R] {h' h : R} {fs : List R}
    (hle : DistLe h' h) (hcov : IsZariskiCover h fs) : IsZariskiCover h' fs := by
  rcases hle with ⟨k₁, c, hc⟩
  rcases hcov with ⟨k₂, cs, hlen, hsum⟩
  refine ⟨k₁ * k₂, cs.map (c ^ k₂ * ·), by simp [hlen], ?_⟩
  rw [mul_listSum_zipWith, hsum, ← mul_pow_r, ← hc, pow_mul_r]

/-! ### Part 3: Conjunct 1 — Inductive Binary Factorization of Finite Zariski Covers -/

private lemma binary_factorization {R : Type} [CommRing R] (h f : R) (fs : List R)
    (hcov : IsZariskiCover h (f :: fs)) :
    ∃ u v : R, IsZariskiCover h [u, v] ∧ DistLe (h * u) (h * f) ∧ IsZariskiCover (h * v) fs := by
  rcases hcov with ⟨k, cs, hlen, hsum⟩
  cases cs with
  | nil => simp at hlen
  | cons c cs' =>
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [List.zipWith_cons_cons, listSum] at hsum
    refine ⟨c * f, listSum (List.zipWith (· * ·) cs' fs), ?_, ?_, ?_⟩
    · refine ⟨k, [1, 1], rfl, ?_⟩
      simp only [List.zipWith_cons_cons, List.zipWith_nil_left, listSum, one_mul, add_zero]
      exact hsum
    · refine ⟨1, c, ?_⟩
      rw [pow_one_r, ← mul_assoc, mul_comm h c, mul_assoc]
    · refine ⟨1, cs'.map (h * ·), by simp [hlen], ?_⟩
      rw [mul_listSum_zipWith, pow_one_r]

/-! ### Part 4: Conjunct 2 — 2-Element Čech Nerve Collapse -/

private lemma cech2_iff_binaryPullback {R : Type} [CommRing R]
    (F : ZariskiPresheaf R) (h f g : R) :
    SatisfiesCechOn F h [f, g] ↔ IsBinaryPullbackSquare F h f g := by
  constructor
  · intro ⟨hsep, hglue⟩
    constructor
    · intro x y hf hg hxf hxg
      apply hsep x y
      intro i hi
      rcases i with ⟨iv, hiv⟩
      match iv with
      | 0 => exact hxf
      | 1 => exact hxg
      | n + 2 => simp at hiv; omega
    · intro xf xg hfgf hfgg hcompat
      let xs : ∀ i : Fin ([f, g] : List R).length, F.sec (h * ([f, g] : List R)[i]) :=
        fun ⟨iv, hiv⟩ =>
          match iv, hiv with
          | 0, _ => xf
          | 1, _ => xg
      have hdat : IsCechDatum F h [f, g] xs := by
        intro ⟨i, hi_lt⟩ ⟨j, hj_lt⟩ hi hj
        match i, j with
        | 0, 0 =>
          change F.res hi xf = F.res hj xf
          rfl
        | 1, 1 =>
          change F.res hi xg = F.res hj xg
          rfl
        | 0, 1 =>
          exact hcompat
        | 1, 0 =>
          change F.res hi xg = F.res hj xf
          have heq : h * (g * f) = h * (f * g) := by rw [mul_comm g f]
          have h1 : DistLe (h * (g * f)) (h * (f * g)) := by rw [heq]; exact distLe_refl _
          rw [← F.res_comp h1 hfgg hi, ← F.res_comp h1 hfgf hj, hcompat]
      rcases hglue xs hdat with ⟨x, hx⟩
      exact ⟨x, fun hf => hx ⟨0, by simp⟩ hf, fun hg => hx ⟨1, by simp⟩ hg⟩
  · intro ⟨hsep, hglue⟩
    constructor
    · intro x y hxy
      exact hsep x y (distLe_mul_left h f) (distLe_mul_left h g)
        (hxy ⟨0, by simp⟩ _) (hxy ⟨1, by simp⟩ _)
    · intro xs hdat
      have hcompat := hdat ⟨0, by simp⟩ ⟨1, by simp⟩
        (distLe_mul_assoc_left h f g) (distLe_mul_assoc_right h f g)
      rcases hglue (xs ⟨0, by simp⟩) (xs ⟨1, by simp⟩)
        (distLe_mul_assoc_left h f g) (distLe_mul_assoc_right h f g) hcompat with ⟨x, hxf, hxg⟩
      refine ⟨x, fun ⟨iv, hiv⟩ hi => ?_⟩
      match iv with
      | 0 => exact hxf hi
      | 1 => exact hxg hi
      | n + 2 => simp at hiv; omega

/-! ### Part 5: Conjunct 3 — Main Reduction Theorem (Čech Descent ↔ Binary + Empty) -/

private lemma cechDescent_of_binaryDescent {R : Type} [CommRing R]
    (F : ZariskiPresheaf R) (hbin : SatisfiesBinaryZariskiDescent F) :
    SatisfiesCechDescent F := by
  rcases hbin with ⟨hempty, hpull⟩
  intro h fs hcov
  induction fs generalizing h with
  | nil =>
    rcases hcov with ⟨k, cs, hlen, hsum⟩
    cases cs with
    | nil =>
      simp only [List.zipWith_nil_left, listSum] at hsum
      have hnil : ∃ k : ℕ, h ^ k = 0 := ⟨k, hsum.symm⟩
      rcases hempty h hnil with ⟨⟨x₀, _⟩, huniq⟩
      refine ⟨fun x y _ => huniq x y, fun _ _ => ⟨x₀, fun i => Fin.elim0 i⟩⟩
    | cons _ _ => simp at hlen
  | cons f fs ih =>
    rcases binary_factorization h f fs hcov with ⟨u, v, huv, huf, hv_cov⟩
    have hpb := hpull h u v huv
    have h_hu_h : DistLe (h * u) h := distLe_mul_left h u
    have h_hv_h : DistLe (h * v) h := distLe_mul_left h v
    have h_hf_h : DistLe (h * f) h := distLe_mul_left h f
    have h_huv_hu : DistLe (h * (u * v)) (h * u) := distLe_mul_assoc_left h u v
    have h_huv_hv : DistLe (h * (u * v)) (h * v) := distLe_mul_assoc_right h u v
    constructor
    · -- Separation on (h, f :: fs)
      intro x y hxy
      apply hpb.1 x y h_hu_h h_hv_h
      · rw [← F.res_comp huf h_hf_h h_hu_h, ← F.res_comp huf h_hf_h h_hu_h]
        exact congrArg (F.res huf) (hxy ⟨0, by simp⟩ h_hf_h)
      · apply (ih (h * v) hv_cov).1
        intro j hj
        have hj' : DistLe ((h * v) * fs[j]) (h * fs[j]) :=
          ⟨1, v, by rw [pow_one_r, mul_right_comm h v fs[j], mul_comm (h * fs[j]) v]⟩
        have h_hfsj_h : DistLe (h * fs[j]) h := distLe_mul_left h fs[j]
        have h_tot : DistLe ((h * v) * fs[j]) h := distLe_trans hj h_hv_h
        rw [F.res_comp hj h_hv_h h_tot, F.res_comp hj h_hv_h h_tot,
            ← F.res_comp hj' h_hfsj_h h_tot, ← F.res_comp hj' h_hfsj_h h_tot]
        exact congrArg (F.res hj') (hxy ⟨j.1 + 1, by simp⟩ h_hfsj_h)
    · -- Gluing on (h, f :: fs)
      intro xs hdat
      let x0 : F.sec (h * f) := xs ⟨0, by simp⟩
      let xu : F.sec (h * u) := F.res huf x0
      have h_hv_fsj : ∀ j : Fin fs.length, DistLe ((h * v) * fs[j]) (h * fs[j]) := fun j =>
        ⟨1, v, by rw [pow_one_r, mul_right_comm h v fs[j], mul_comm (h * fs[j]) v]⟩
      let ys : ∀ j : Fin fs.length, F.sec ((h * v) * fs[j]) :=
        fun j => F.res (h_hv_fsj j) (xs ⟨j.1 + 1, by simp⟩)
      have hys_dat : IsCechDatum F (h * v) fs ys := by
        intro j₁ j₂ hj1 hj2
        have h_base : DistLe ((h * v) * (fs[j₁] * fs[j₂])) (h * (fs[j₁] * fs[j₂])) :=
          ⟨1, v, by rw [pow_one_r, mul_right_comm h v (fs[j₁] * fs[j₂]), mul_comm _ v]⟩
        have h1_mid : DistLe (h * (fs[j₁] * fs[j₂])) (h * fs[j₁]) :=
          distLe_mul_assoc_left h fs[j₁] fs[j₂]
        have h2_mid : DistLe (h * (fs[j₁] * fs[j₂])) (h * fs[j₂]) :=
          distLe_mul_assoc_right h fs[j₁] fs[j₂]
        have h1_tot : DistLe ((h * v) * (fs[j₁] * fs[j₂])) (h * fs[j₁]) :=
          distLe_trans h_base h1_mid
        have h2_tot : DistLe ((h * v) * (fs[j₁] * fs[j₂])) (h * fs[j₂]) :=
          distLe_trans h_base h2_mid
        change F.res hj1 (F.res (h_hv_fsj j₁) (xs ⟨j₁.1 + 1, by simp⟩)) =
               F.res hj2 (F.res (h_hv_fsj j₂) (xs ⟨j₂.1 + 1, by simp⟩))
        rw [F.res_comp hj1 (h_hv_fsj j₁) h1_tot, F.res_comp hj2 (h_hv_fsj j₂) h2_tot,
            ← F.res_comp h_base h1_mid h1_tot, ← F.res_comp h_base h2_mid h2_tot]
        exact congrArg (F.res h_base) (hdat ⟨j₁.1 + 1, by simp⟩ ⟨j₂.1 + 1, by simp⟩ h1_mid h2_mid)
      rcases (ih (h * v) hv_cov).2 ys hys_dat with ⟨xv, hxv⟩
      -- Show xu and xv agree on h * (u * v) using IH separation on (h * (u * v), fs)
      have huv_cov : IsZariskiCover (h * (u * v)) fs := zariskiCover_pullback h_huv_hv hv_cov
      have hcompat : F.res h_huv_hu xu = F.res h_huv_hv xv := by
        apply (ih (h * (u * v)) huv_cov).1
        intro j hj
        have h_uvj_hvj : DistLe ((h * (u * v)) * fs[j]) ((h * v) * fs[j]) :=
          ⟨1, u, by rw [pow_one_r]; ac_rfl⟩
        have h_uvj_hfj : DistLe ((h * (u * v)) * fs[j]) (h * (f * fs[j])) := by
          have h1 : DistLe ((h * (u * v)) * fs[j]) ((h * u) * fs[j]) :=
            ⟨1, v, by
              rw [pow_one_r, ← mul_assoc h u v, mul_right_comm (h * u) v fs[j], mul_comm _ v]⟩
          have h2 : DistLe ((h * u) * fs[j]) ((h * f) * fs[j]) := distLe_mul_compat_clean fs[j] huf
          have h3 : DistLe ((h * f) * fs[j]) (h * (f * fs[j])) := by
            rw [mul_assoc]; exact distLe_refl _
          exact distLe_trans h1 (distLe_trans h2 h3)
        have h_hfj_hf : DistLe (h * (f * fs[j])) (h * f) := distLe_mul_assoc_left h f fs[j]
        have h_hfj_hfsj : DistLe (h * (f * fs[j])) (h * fs[j]) := distLe_mul_assoc_right h f fs[j]
        have h_tot_f : DistLe ((h * (u * v)) * fs[j]) (h * f) := distLe_trans h_uvj_hfj h_hfj_hf
        have h_tot_j : DistLe ((h * (u * v)) * fs[j]) (h * fs[j]) :=
          distLe_trans h_uvj_hfj h_hfj_hfsj
        have h_lhs : F.res hj (F.res h_huv_hu xu) = F.res h_uvj_hfj (F.res h_hfj_hf x0) := by
          have h_tot_u : DistLe ((h * (u * v)) * fs[j]) (h * u) := distLe_trans hj h_huv_hu
          change F.res hj (F.res h_huv_hu (F.res huf x0)) = _
          rw [F.res_comp hj h_huv_hu h_tot_u, F.res_comp h_tot_u huf h_tot_f,
              ← F.res_comp h_uvj_hfj h_hfj_hf h_tot_f]
        have h_rhs : F.res hj (F.res h_huv_hv xv) =
            F.res h_uvj_hfj (F.res h_hfj_hfsj (xs ⟨j.1 + 1, by simp⟩)) := by
          have h_tot_v : DistLe ((h * (u * v)) * fs[j]) (h * v) := distLe_trans hj h_huv_hv
          have h_hvj_hv : DistLe ((h * v) * fs[j]) (h * v) := distLe_mul_left (h * v) fs[j]
          rw [F.res_comp hj h_huv_hv h_tot_v, ← F.res_comp h_uvj_hvj h_hvj_hv h_tot_v,
              hxv j h_hvj_hv]
          change F.res h_uvj_hvj (F.res (h_hv_fsj j) (xs ⟨j.1 + 1, by simp⟩)) = _
          rw [F.res_comp h_uvj_hvj (h_hv_fsj j) h_tot_j,
              ← F.res_comp h_uvj_hfj h_hfj_hfsj h_tot_j]
        rw [h_lhs, h_rhs]
        exact congrArg (F.res h_uvj_hfj) (hdat ⟨0, by simp⟩ ⟨j.1 + 1, by simp⟩ h_hfj_hf h_hfj_hfsj)
      -- Glue xu and xv to x : F.sec h
      rcases hpb.2 xu xv h_huv_hu h_huv_hv hcompat with ⟨x, hxu, hxv_eq⟩
      refine ⟨x, fun i hi => ?_⟩
      -- Verify F.res hi x = xs i via binary separation on (h * (f :: fs)[i], u, v)
      have hi_cov : IsZariskiCover (h * (f :: fs)[i]) [u, v] := zariskiCover_pullback hi huv
      have hpb_i := hpull (h * (f :: fs)[i]) u v hi_cov
      apply hpb_i.1 (F.res hi x) (xs i) (distLe_mul_left _ u) (distLe_mul_left _ v)
      · -- Restriction to (h * (f :: fs)[i]) * u
        have h_iu_hu : DistLe ((h * (f :: fs)[i]) * u) (h * u) :=
          ⟨1, (f :: fs)[i], by rw [pow_one_r, mul_right_comm h (f :: fs)[i] u, mul_comm (h * u)]⟩
        have h_iu_hfi : DistLe ((h * (f :: fs)[i]) * u) (h * (f * (f :: fs)[i])) := by
          have h1 : DistLe ((h * (f :: fs)[i]) * u) ((h * u) * (f :: fs)[i]) := by
            rw [mul_assoc, mul_comm ((f :: fs)[i]) u, ← mul_assoc]; exact distLe_refl _
          have h2 : DistLe ((h * u) * (f :: fs)[i]) ((h * f) * (f :: fs)[i]) :=
            distLe_mul_compat_clean ((f :: fs)[i]) huf
          have h3 : DistLe ((h * f) * (f :: fs)[i]) (h * (f * (f :: fs)[i])) := by
            rw [mul_assoc]; exact distLe_refl _
          exact distLe_trans h1 (distLe_trans h2 h3)
        have h_hfi_hf : DistLe (h * (f * (f :: fs)[i])) (h * f) :=
          distLe_mul_assoc_left h f (f :: fs)[i]
        have h_hfi_hi : DistLe (h * (f * (f :: fs)[i])) (h * (f :: fs)[i]) :=
          distLe_mul_assoc_right h f (f :: fs)[i]
        have h_tot_h : DistLe ((h * (f :: fs)[i]) * u) h :=
          distLe_trans (distLe_mul_left _ u) hi
        have h_tot_f : DistLe ((h * (f :: fs)[i]) * u) (h * f) := distLe_trans h_iu_hfi h_hfi_hf
        rw [F.res_comp (distLe_mul_left _ u) hi h_tot_h,
            ← F.res_comp h_iu_hu h_hu_h h_tot_h, hxu h_hu_h]
        change F.res h_iu_hu (F.res huf x0) = F.res (distLe_mul_left _ u) (xs i)
        rw [F.res_comp h_iu_hu huf h_tot_f, ← F.res_comp h_iu_hfi h_hfi_hf h_tot_f,
            ← F.res_comp h_iu_hfi h_hfi_hi (distLe_mul_left _ u)]
        exact congrArg (F.res h_iu_hfi) (hdat ⟨0, by simp⟩ i h_hfi_hf h_hfi_hi)
      · -- Restriction to (h * (f :: fs)[i]) * v
        rcases i with ⟨iv, hiv⟩
        match iv with
        | 0 =>
          have h_fv_hv : DistLe ((h * f) * v) (h * v) :=
            ⟨1, f, by rw [pow_one_r, mul_right_comm h f v, mul_comm (h * v) f]⟩
          have h_fv_cov : IsZariskiCover ((h * f) * v) fs := zariskiCover_pullback h_fv_hv hv_cov
          apply (ih ((h * f) * v) h_fv_cov).1
          intro j hj
          have h_tot_h : DistLe (((h * f) * v) * fs[j]) h :=
            distLe_trans hj (distLe_trans (distLe_mul_left _ v) hi)
          have h_tot_v : DistLe (((h * f) * v) * fs[j]) (h * v) :=
            distLe_trans hj h_fv_hv
          have h_fvj_hvj : DistLe (((h * f) * v) * fs[j]) ((h * v) * fs[j]) :=
            distLe_mul_compat_clean fs[j] h_fv_hv
          have h_fvj_hfj : DistLe (((h * f) * v) * fs[j]) (h * (f * fs[j])) :=
            ⟨1, v, by
              rw [pow_one_r, mul_right_comm (h * f) v fs[j], mul_assoc h f fs[j], mul_comm _ v]⟩
          have h_hfj_hf : DistLe (h * (f * fs[j])) (h * f) := distLe_mul_assoc_left h f fs[j]
          have h_hfj_hfsj : DistLe (h * (f * fs[j])) (h * fs[j]) := distLe_mul_assoc_right h f fs[j]
          have h_tot_j : DistLe (((h * f) * v) * fs[j]) (h * fs[j]) :=
            distLe_trans h_fvj_hfj h_hfj_hfsj
          have h_hvj_hv : DistLe ((h * v) * fs[j]) (h * v) := distLe_mul_left (h * v) fs[j]
          have h_lhs : F.res hj (F.res (distLe_mul_left _ v) (F.res hi x)) =
              F.res h_fvj_hfj (F.res h_hfj_hfsj (xs ⟨j.1 + 1, by simp⟩)) := by
            rw [F.res_comp (distLe_mul_left _ v) hi (distLe_trans (distLe_mul_left _ v) hi),
                F.res_comp hj (distLe_trans (distLe_mul_left _ v) hi) h_tot_h,
                ← F.res_comp h_tot_v h_hv_h h_tot_h, hxv_eq h_hv_h,
                ← F.res_comp h_fvj_hvj h_hvj_hv h_tot_v, hxv j h_hvj_hv]
            change F.res h_fvj_hvj (F.res (h_hv_fsj j) (xs ⟨j.1 + 1, by simp⟩)) = _
            rw [F.res_comp h_fvj_hvj (h_hv_fsj j) h_tot_j,
                ← F.res_comp h_fvj_hfj h_hfj_hfsj h_tot_j]
          have h_rhs : F.res hj (F.res (distLe_mul_left _ v) (xs ⟨0, hiv⟩)) =
              F.res h_fvj_hfj (F.res h_hfj_hf (xs ⟨0, hiv⟩)) := by
            have h_tot_f : DistLe (((h * f) * v) * fs[j]) (h * f) :=
              distLe_trans h_fvj_hfj h_hfj_hf
            rw [F.res_comp hj (distLe_mul_left _ v) h_tot_f,
                ← F.res_comp h_fvj_hfj h_hfj_hf h_tot_f]
          rw [h_lhs, h_rhs]
          exact congrArg (F.res h_fvj_hfj)
            (hdat ⟨0, hiv⟩ ⟨j.1 + 1, by simp⟩ h_hfj_hf h_hfj_hfsj).symm
        | j + 1 =>
          have hj_lt : j < fs.length := Nat.lt_of_succ_lt_succ hiv
          let j' : Fin fs.length := ⟨j, hj_lt⟩
          have h_eq : (h * (f :: fs)[j + 1]'hiv) * v = (h * v) * fs[j'] := by
            change (h * fs[j']) * v = (h * v) * fs[j']
            rw [mul_assoc, mul_comm fs[j'] v, ← mul_assoc]
          have h_iso : DistLe ((h * (f :: fs)[j + 1]'hiv) * v) ((h * v) * fs[j']) := by
            rw [h_eq]; exact distLe_refl _
          have h_hvj_hv : DistLe ((h * v) * fs[j']) (h * v) := distLe_mul_left (h * v) fs[j']
          have h_tot_h : DistLe ((h * (f :: fs)[j + 1]'hiv) * v) h :=
            distLe_trans (distLe_mul_left _ v) hi
          have h_tot_v : DistLe ((h * (f :: fs)[j + 1]'hiv) * v) (h * v) :=
            distLe_trans h_iso h_hvj_hv
          rw [F.res_comp (distLe_mul_left _ v) hi h_tot_h,
              ← F.res_comp h_tot_v h_hv_h h_tot_h, hxv_eq h_hv_h,
              ← F.res_comp h_iso h_hvj_hv h_tot_v, hxv j' h_hvj_hv]
          change F.res h_iso (F.res (h_hv_fsj j') (xs ⟨j + 1, hiv⟩)) =
                 F.res (distLe_mul_left _ v) (xs ⟨j + 1, hiv⟩)
          exact F.res_comp h_iso (h_hv_fsj j') (distLe_mul_left _ v) (xs ⟨j + 1, hiv⟩)

private lemma cechDescent_iff_binaryDescent {R : Type} [CommRing R] (F : ZariskiPresheaf R) :
    SatisfiesCechDescent F ↔ SatisfiesBinaryZariskiDescent F := by
  constructor
  · intro hcech
    constructor
    · intro h ⟨k, hk⟩
      have hcov : IsZariskiCover h [] := ⟨k, [], rfl, by simp [listSum, hk]⟩
      rcases hcech h [] hcov with ⟨hsep, hglue⟩
      have hdat : IsCechDatum F h [] (fun i => Fin.elim0 i) := fun i => Fin.elim0 i
      rcases hglue (fun i => Fin.elim0 i) hdat with ⟨x₀, _⟩
      exact ⟨⟨x₀, trivial⟩, fun x y => hsep x y (fun i => Fin.elim0 i)⟩
    · intro h f g hcov
      exact (cech2_iff_binaryPullback F h f g).mp (hcech h [f, g] hcov)
  · exact cechDescent_of_binaryDescent F

/-! ### Part 6: Conjunct 4 — Necessity of the Empty-Cover Condition -/

private def constBoolPresheaf (R : Type) [CommRing R] : ZariskiPresheaf R where
  sec _ := Bool
  res _ b := b
  res_id _ _ _ := rfl
  res_comp _ _ _ _ := rfl

private lemma emptyCover_necessary (R : Type) [CommRing R] :
    ∃ F : ZariskiPresheaf R,
      (∀ h f g : R, IsZariskiCover h [f, g] → IsBinaryPullbackSquare F h f g) ∧
      ¬ SatisfiesEmptyCover F ∧ ¬ SatisfiesCechDescent F := by
  refine ⟨constBoolPresheaf R, ?_, ?_, ?_⟩
  · intro h f g _
    exact ⟨fun _ _ _ _ h1 _ => h1, fun xf _ _ _ hfg => ⟨xf, fun _ => rfl, fun _ => hfg⟩⟩
  · intro hempty
    have h0 : ∃ k : ℕ, (0 : R) ^ k = 0 := ⟨1, pow_one_r 0⟩
    have htf : (true : Bool) = false := (hempty 0 h0).2 true false
    exact Bool.noConfusion htf
  · intro hcech
    have hempty := ((cechDescent_iff_binaryDescent (constBoolPresheaf R)).mp hcech).1
    have h0 : ∃ k : ℕ, (0 : R) ^ k = 0 := ⟨1, pow_one_r 0⟩
    have htf : (true : Bool) = false := (hempty 0 h0).2 true false
    exact Bool.noConfusion htf

/-! ### Part 7: Conjunct 5 — Concrete Structure Sheaf `RingLoc R` & Mayer–Vietoris Descent -/

private lemma ringLocRel_refl {R : Type} [CommRing R] (f : R) (p : R × ℕ) :
    RingLocRel R f p p :=
  ⟨0, by rw [sub_self_r, mul_zero]⟩

private lemma ringLocRel_symm {R : Type} [CommRing R] (f : R) {p q : R × ℕ}
    (h : RingLocRel R f p q) : RingLocRel R f q p := by
  rcases h with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  rw [← neg_sub_r, mul_neg, hn, neg_zero]

private lemma ringLocRel_trans {R : Type} [CommRing R] (f : R) {p q r : R × ℕ}
    (h1 : RingLocRel R f p q) (h2 : RingLocRel R f q r) : RingLocRel R f p r := by
  rcases h1 with ⟨n₁, hn1⟩
  rcases h2 with ⟨n₂, hn2⟩
  refine ⟨n₁ + n₂ + q.2, ?_⟩
  have hterm1 : f ^ (n₁ + n₂ + q.2) * (f ^ r.2 * p.1 - f ^ p.2 * r.1) =
      f ^ n₂ * f ^ r.2 * (f ^ n₁ * (f ^ q.2 * p.1 - f ^ p.2 * q.1)) +
      f ^ n₁ * f ^ p.2 * (f ^ n₂ * (f ^ r.2 * q.1 - f ^ q.2 * r.1)) := by
    rw [mul_sub_r, mul_sub_r, mul_sub_r, mul_sub_r, mul_sub_r]
    have ha : f ^ (n₁ + n₂ + q.2) * (f ^ r.2 * p.1) =
        f ^ n₂ * f ^ r.2 * (f ^ n₁ * (f ^ q.2 * p.1)) := by
      rw [pow_add_r, pow_add_r]; ac_rfl
    have hb : f ^ n₂ * f ^ r.2 * (f ^ n₁ * (f ^ p.2 * q.1)) =
        f ^ n₁ * f ^ p.2 * (f ^ n₂ * (f ^ r.2 * q.1)) := by ac_rfl
    have hc : f ^ (n₁ + n₂ + q.2) * (f ^ p.2 * r.1) =
        f ^ n₁ * f ^ p.2 * (f ^ n₂ * (f ^ q.2 * r.1)) := by
      rw [pow_add_r, pow_add_r]; ac_rfl
    rw [ha, hc, hb, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
        add_assoc, neg_add_cancel_left]
  rw [hterm1, hn1, hn2, mul_zero, mul_zero, add_zero]

private lemma ringLoc_eq_iff {R : Type} [CommRing R] (f : R) (p q : R × ℕ) :
    (Quot.mk (RingLocRel R f) p : RingLoc R f) = Quot.mk (RingLocRel R f) q ↔
      RingLocRel R f p q := by
  constructor
  · intro h
    let S : Setoid (R × ℕ) :=
      ⟨RingLocRel R f, ⟨ringLocRel_refl f, ringLocRel_symm f, ringLocRel_trans f⟩⟩
    exact @Quotient.exact _ S p q h
  · exact Quot.sound

private lemma ringLoc_scale {R : Type} [CommRing R] (f a : R) (m d : ℕ) :
    Quot.mk (RingLocRel R f) (a, m) = Quot.mk (RingLocRel R f) (f ^ d * a, m + d) := by
  apply Quot.sound
  refine ⟨0, ?_⟩
  dsimp only
  rw [pow_zero_r, one_mul, pow_add_r, show f ^ m * f ^ d * a = f ^ m * (f ^ d * a) by ac_rfl,
      sub_self_r]

private lemma ringLocMap_wellDef {R : Type} [CommRing R] (g f c : R) (k : ℕ) (h : g ^ k = c * f)
    {p q : R × ℕ} (hpq : RingLocRel R f p q) :
    RingLocRel R g (c ^ p.2 * p.1, k * p.2) (c ^ q.2 * q.1, k * q.2) := by
  rcases hpq with ⟨n, hn⟩
  refine ⟨k * n, ?_⟩
  have heq : g ^ (k * n) * (g ^ (k * q.2) * (c ^ p.2 * p.1) - g ^ (k * p.2) * (c ^ q.2 * q.1)) =
      c ^ n * c ^ p.2 * c ^ q.2 * (f ^ n * (f ^ q.2 * p.1 - f ^ p.2 * q.1)) := by
    rw [pow_mul_r, pow_mul_r, pow_mul_r, h, mul_pow_r, mul_pow_r, mul_pow_r,
        mul_sub_r, mul_sub_r, mul_sub_r]
    have h1 : c ^ n * f ^ n * (c ^ q.2 * f ^ q.2 * (c ^ p.2 * p.1)) =
        c ^ n * c ^ p.2 * c ^ q.2 * (f ^ n * (f ^ q.2 * p.1)) := by ac_rfl
    have h2 : c ^ n * f ^ n * (c ^ p.2 * f ^ p.2 * (c ^ q.2 * q.1)) =
        c ^ n * c ^ p.2 * c ^ q.2 * (f ^ n * (f ^ p.2 * q.1)) := by ac_rfl
    rw [h1, h2]
  rw [heq, hn, mul_zero]

private def ringLocMapWith {R : Type} [CommRing R] (g f c : R) (k : ℕ) (h : g ^ k = c * f) :
    RingLoc R f → RingLoc R g :=
  Quot.lift (fun p => Quot.mk (RingLocRel R g) (c ^ p.2 * p.1, k * p.2))
    (fun _ _ hpq => Quot.sound (ringLocMap_wellDef g f c k h hpq))

private lemma pow_sub_pow_factor {R : Type} [CommRing R] (x y : R) (m : ℕ) :
    ∃ t : R, x ^ m - y ^ m = t * (x - y) := by
  induction m with
  | zero => exact ⟨0, by rw [pow_zero_r, pow_zero_r, sub_self_r, zero_mul]⟩
  | succ m ih =>
    rcases ih with ⟨t, ht⟩
    refine ⟨x ^ m + t * y, ?_⟩
    rw [pow_succ_r, pow_succ_r, add_mul, mul_sub_r, mul_assoc t y, mul_comm y (x - y),
        ← mul_assoc t (x - y) y, ← ht, sub_mul_r]
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc,
        neg_add_cancel_left]

private lemma ringLocMapWith_indep {R : Type} [CommRing R] (g f c₁ c₂ : R) (k₁ k₂ : ℕ)
    (h1 : g ^ k₁ = c₁ * f) (h2 : g ^ k₂ = c₂ * f) (x : RingLoc R f) :
    ringLocMapWith g f c₁ k₁ h1 x = ringLocMapWith g f c₂ k₂ h2 x := by
  induction x using Quot.ind with
  | _ p =>
  rcases p with ⟨a, m⟩
  apply Quot.sound
  have hdiff : g ^ k₁ * (c₁ * g ^ k₂ - c₂ * g ^ k₁) = 0 := by
    rw [h1, mul_sub_r]
    have hA : c₁ * f * (c₁ * g ^ k₂) = c₁ * c₁ * c₂ * f * f := by rw [h2]; ac_rfl
    have hB : c₁ * f * (c₂ * (c₁ * f)) = c₁ * c₁ * c₂ * f * f := by ac_rfl
    rw [hA, hB, sub_self_r]
  rcases pow_sub_pow_factor (c₁ * g ^ k₂) (c₂ * g ^ k₁) m with ⟨t, ht⟩
  refine ⟨k₁, ?_⟩
  have hrel : g ^ k₁ * (g ^ (k₂ * m) * (c₁ ^ m * a) - g ^ (k₁ * m) * (c₂ ^ m * a)) =
      a * t * (g ^ k₁ * (c₁ * g ^ k₂ - c₂ * g ^ k₁)) := by
    have hpow1 : g ^ (k₂ * m) * (c₁ ^ m * a) = (c₁ * g ^ k₂) ^ m * a := by
      rw [pow_mul_r, mul_pow_r]; ac_rfl
    have hpow2 : g ^ (k₁ * m) * (c₂ ^ m * a) = (c₂ * g ^ k₁) ^ m * a := by
      rw [pow_mul_r, mul_pow_r]; ac_rfl
    rw [hpow1, hpow2, ← sub_mul_r, ht]; ac_rfl
  rw [hrel, hdiff, mul_zero]

private noncomputable def ringLocRes {R : Type} [CommRing R] {g f : R} (hgf : DistLe g f) :
    RingLoc R f → RingLoc R g :=
  ringLocMapWith g f (Classical.choose (Classical.choose_spec hgf))
    (Classical.choose hgf) (Classical.choose_spec (Classical.choose_spec hgf))

private lemma ringLocRes_isRingLocMap {R : Type} [CommRing R] {g f : R} (hgf : DistLe g f) :
    IsRingLocMap R g f (ringLocRes hgf) := by
  intro k c hkc a m
  exact ringLocMapWith_indep g f _ c _ k _ hkc (Quot.mk (RingLocRel R f) (a, m))

private lemma ringLocRes_id {R : Type} [CommRing R] (f : R) (h : DistLe f f) (x : RingLoc R f) :
    ringLocRes h x = x := by
  induction x using Quot.ind with
  | _ p =>
  rcases p with ⟨a, m⟩
  rw [ringLocRes_isRingLocMap h 1 1 (by rw [pow_one_r, one_mul]) a m]
  rw [one_pow_r, one_mul, Nat.one_mul]

private lemma ringLocRes_comp {R : Type} [CommRing R] {h g f : R}
    (hg : DistLe h g) (gf : DistLe g f) (hf : DistLe h f) (x : RingLoc R f) :
    ringLocRes hg (ringLocRes gf x) = ringLocRes hf x := by
  have ⟨k₁, c₁, h1⟩ := hg
  have ⟨k₂, c₂, h2⟩ := gf
  have h3 : h ^ (k₁ * k₂) = (c₁ ^ k₂ * c₂) * f := by
    rw [pow_mul_r, h1, mul_pow_r, h2, mul_assoc]
  induction x using Quot.ind with
  | _ p =>
  rcases p with ⟨a, m⟩
  rw [ringLocRes_isRingLocMap gf k₂ c₂ h2 a m]
  rw [ringLocRes_isRingLocMap hg k₁ c₁ h1 (c₂ ^ m * a) (k₂ * m)]
  rw [ringLocRes_isRingLocMap hf (k₁ * k₂) (c₁ ^ k₂ * c₂) h3 a m]
  rw [mul_pow_r, ← pow_mul_r, mul_assoc, Nat.mul_assoc]

private lemma power_linear_comb {R : Type} [CommRing R] (a b f g : R) :
    ∀ (m r s : ℕ), r + s = m → ∃ A B : R, A * f ^ r + B * g ^ s = (a * f + b * g) ^ m := by
  intro m
  induction m with
  | zero =>
    intro r s hrs
    have hr : r = 0 := by omega
    have hs : s = 0 := by omega
    subst hr; subst hs
    exact ⟨1, 0, by rw [pow_zero_r, pow_zero_r, pow_zero_r, one_mul, zero_mul, add_zero]⟩
  | succ m ih =>
    intro r s hrs
    cases r with
    | zero =>
      exact ⟨(a * f + b * g) ^ (m + 1), 0, by rw [pow_zero_r, mul_one, zero_mul, add_zero]⟩
    | succ r' =>
      cases s with
      | zero =>
        exact ⟨0, (a * f + b * g) ^ (m + 1), by rw [pow_zero_r, mul_one, zero_mul, zero_add]⟩
      | succ s' =>
        rcases ih r' (s' + 1) (by omega) with ⟨A₁, B₁, h1⟩
        rcases ih (r' + 1) s' (by omega) with ⟨A₂, B₂, h2⟩
        refine ⟨a * A₁ + b * g * A₂, a * f * B₁ + b * B₂, ?_⟩
        calc (a * A₁ + b * g * A₂) * f ^ (r' + 1) + (a * f * B₁ + b * B₂) * g ^ (s' + 1)
            = a * f * (A₁ * f ^ r' + B₁ * g ^ (s' + 1)) +
              b * g * (A₂ * f ^ (r' + 1) + B₂ * g ^ s') := by
              rw [add_mul, add_mul, mul_add, mul_add]
              have t1 : a * A₁ * f ^ (r' + 1) = a * f * (A₁ * f ^ r') := by rw [pow_succ_r]; ac_rfl
              have t2 : b * g * A₂ * f ^ (r' + 1) = b * g * (A₂ * f ^ (r' + 1)) := by ac_rfl
              have t3 : a * f * B₁ * g ^ (s' + 1) = a * f * (B₁ * g ^ (s' + 1)) := by ac_rfl
              have t4 : b * B₂ * g ^ (s' + 1) = b * g * (B₂ * g ^ s') := by rw [pow_succ_r]; ac_rfl
              rw [t1, t2, t3, t4]; ac_rfl
          _ = (a * f + b * g) ^ (m + 1) := by
              rw [h1, h2, ← add_mul, mul_comm, ← pow_succ_r]

private lemma ringLoc_binary_cover_pow {R : Type} [CommRing R] {h f g : R}
    (hcov : IsZariskiCover h [f, g]) (N : ℕ) :
    ∃ (e : ℕ) (A B : R), A * f ^ N + B * g ^ N = h ^ e := by
  rcases hcov with ⟨k, cs, hlen, hsum⟩
  cases cs with
  | nil => simp at hlen
  | cons a cs1 =>
    cases cs1 with
    | nil => simp at hlen
    | cons b cs2 =>
      cases cs2 with
      | cons _ _ => simp at hlen
      | nil =>
        simp only [List.zipWith_cons_cons, List.zipWith_nil_left, listSum, add_zero] at hsum
        rcases power_linear_comb a b f g (N + N) N N rfl with ⟨A, B, hAB⟩
        refine ⟨k * (N + N), A, B, ?_⟩
        rw [hAB, hsum, pow_mul_r]

private lemma ringLoc_satisfiesBinary {R : Type} [CommRing R] :
    SatisfiesBinaryZariskiDescent
      (⟨RingLoc R, ringLocRes, ringLocRes_id, ringLocRes_comp⟩ : ZariskiPresheaf R) := by
  constructor
  · -- Empty cover
    intro h ⟨k, hk⟩
    refine ⟨⟨Quot.mk (RingLocRel R h) (0, 0), trivial⟩, fun x y => ?_⟩
    induction x using Quot.ind with
    | _ p =>
    induction y using Quot.ind with
    | _ q =>
    apply Quot.sound
    exact ⟨k, by rw [hk, zero_mul]⟩
  · -- Binary pullback square
    intro h f g hcov
    constructor
    · -- Injectivity / Separation
      intro x y hf hg hxf hxg
      induction x using Quot.ind with
      | _ p₁ =>
      induction y using Quot.ind with
      | _ p₂ =>
      rcases p₁ with ⟨a₁, m₁⟩
      rcases p₂ with ⟨a₂, m₂⟩
      dsimp only at hxf hxg
      rw [ringLocRes_isRingLocMap hf 1 f (by rw [pow_one_r, mul_comm]) a₁ m₁,
          ringLocRes_isRingLocMap hf 1 f (by rw [pow_one_r, mul_comm]) a₂ m₂] at hxf
      rw [ringLocRes_isRingLocMap hg 1 g (by rw [pow_one_r, mul_comm]) a₁ m₁,
          ringLocRes_isRingLocMap hg 1 g (by rw [pow_one_r, mul_comm]) a₂ m₂] at hxg
      rcases (ringLoc_eq_iff (h * f) _ _).mp hxf with ⟨n₁, hn1⟩
      rcases (ringLoc_eq_iff (h * g) _ _).mp hxg with ⟨n₂, hn2⟩
      simp only [Nat.one_mul] at hn1 hn2
      let d : R := h ^ m₂ * a₁ - h ^ m₁ * a₂
      have hf_ann : h ^ (n₁ + m₁ + m₂) * f ^ (n₁ + m₁ + m₂) * d = 0 := by
        have hfact : (h * f) ^ n₁ * ((h * f) ^ m₂ * (f ^ m₁ * a₁) - (h * f) ^ m₁ * (f ^ m₂ * a₂)) =
            h ^ n₁ * f ^ (n₁ + m₁ + m₂) * d := by
          rw [mul_pow_r, mul_pow_r, mul_pow_r, mul_sub_r, mul_sub_r]
          have h1 : h ^ n₁ * f ^ n₁ * (h ^ m₂ * f ^ m₂ * (f ^ m₁ * a₁)) =
              h ^ n₁ * f ^ (n₁ + m₁ + m₂) * (h ^ m₂ * a₁) := by
            rw [pow_add_r, pow_add_r]; ac_rfl
          have h2 : h ^ n₁ * f ^ n₁ * (h ^ m₁ * f ^ m₁ * (f ^ m₂ * a₂)) =
              h ^ n₁ * f ^ (n₁ + m₁ + m₂) * (h ^ m₁ * a₂) := by
            rw [pow_add_r, pow_add_r]; ac_rfl
          rw [h1, h2]
        rw [hfact] at hn1
        have hpow : h ^ (n₁ + m₁ + m₂) * f ^ (n₁ + m₁ + m₂) * d =
            h ^ (m₁ + m₂) * (h ^ n₁ * f ^ (n₁ + m₁ + m₂) * d) := by
          rw [Nat.add_assoc n₁ m₁ m₂, pow_add_r]; ac_rfl
        rw [hpow, hn1, mul_zero]
      have hg_ann : h ^ (n₂ + m₁ + m₂) * g ^ (n₂ + m₁ + m₂) * d = 0 := by
        have hfact : (h * g) ^ n₂ * ((h * g) ^ m₂ * (g ^ m₁ * a₁) - (h * g) ^ m₁ * (g ^ m₂ * a₂)) =
            h ^ n₂ * g ^ (n₂ + m₁ + m₂) * d := by
          rw [mul_pow_r, mul_pow_r, mul_pow_r, mul_sub_r, mul_sub_r]
          have h1 : h ^ n₂ * g ^ n₂ * (h ^ m₂ * g ^ m₂ * (g ^ m₁ * a₁)) =
              h ^ n₂ * g ^ (n₂ + m₁ + m₂) * (h ^ m₂ * a₁) := by
            rw [pow_add_r, pow_add_r]; ac_rfl
          have h2 : h ^ n₂ * g ^ n₂ * (h ^ m₁ * g ^ m₁ * (g ^ m₂ * a₂)) =
              h ^ n₂ * g ^ (n₂ + m₁ + m₂) * (h ^ m₁ * a₂) := by
            rw [pow_add_r, pow_add_r]; ac_rfl
          rw [h1, h2]
        rw [hfact] at hn2
        have hpow : h ^ (n₂ + m₁ + m₂) * g ^ (n₂ + m₁ + m₂) * d =
            h ^ (m₁ + m₂) * (h ^ n₂ * g ^ (n₂ + m₁ + m₂) * d) := by
          rw [Nat.add_assoc n₂ m₁ m₂, pow_add_r]; ac_rfl
        rw [hpow, hn2, mul_zero]
      let N := max (n₁ + m₁ + m₂) (n₂ + m₁ + m₂)
      have hfN : h ^ N * f ^ N * d = 0 := by
        have hle : n₁ + m₁ + m₂ ≤ N := Nat.le_max_left _ _
        have heq : N = (n₁ + m₁ + m₂) + (N - (n₁ + m₁ + m₂)) := (Nat.add_sub_of_le hle).symm
        rw [heq, pow_add_r h (n₁ + m₁ + m₂), pow_add_r f (n₁ + m₁ + m₂)]
        have hre : h ^ (n₁ + m₁ + m₂) * h ^ (N - (n₁ + m₁ + m₂)) *
            (f ^ (n₁ + m₁ + m₂) * f ^ (N - (n₁ + m₁ + m₂))) * d =
            h ^ (N - (n₁ + m₁ + m₂)) * f ^ (N - (n₁ + m₁ + m₂)) *
            (h ^ (n₁ + m₁ + m₂) * f ^ (n₁ + m₁ + m₂) * d) := by ac_rfl
        rw [hre, hf_ann, mul_zero]
      have hgN : h ^ N * g ^ N * d = 0 := by
        have hle : n₂ + m₁ + m₂ ≤ N := Nat.le_max_right _ _
        have heq : N = (n₂ + m₁ + m₂) + (N - (n₂ + m₁ + m₂)) := (Nat.add_sub_of_le hle).symm
        rw [heq, pow_add_r h (n₂ + m₁ + m₂), pow_add_r g (n₂ + m₁ + m₂)]
        have hre : h ^ (n₂ + m₁ + m₂) * h ^ (N - (n₂ + m₁ + m₂)) *
            (g ^ (n₂ + m₁ + m₂) * g ^ (N - (n₂ + m₁ + m₂))) * d =
            h ^ (N - (n₂ + m₁ + m₂)) * g ^ (N - (n₂ + m₁ + m₂)) *
            (h ^ (n₂ + m₁ + m₂) * g ^ (n₂ + m₁ + m₂) * d) := by ac_rfl
        rw [hre, hg_ann, mul_zero]
      rcases ringLoc_binary_cover_pow hcov N with ⟨e, A, B, hAB⟩
      apply Quot.sound
      refine ⟨e + N, ?_⟩
      change h ^ (e + N) * d = 0
      rw [pow_add_r, ← hAB, add_mul, add_mul]
      have hA : A * f ^ N * h ^ N * d = A * (h ^ N * f ^ N * d) := by ac_rfl
      have hB : B * g ^ N * h ^ N * d = B * (h ^ N * g ^ N * d) := by ac_rfl
      rw [hA, hB, hfN, hgN, mul_zero, mul_zero, add_zero]
    · -- Surjectivity / Pullback Gluing
      intro xf xg hfgf hfgg hcompat
      induction xf using Quot.ind with
      | _ p₁ =>
      induction xg using Quot.ind with
      | _ p₂ =>
      rcases p₁ with ⟨a₁, m₁⟩
      rcases p₂ with ⟨a₂, m₂⟩
      let M := max m₁ m₂
      let a₁' := (h * f) ^ (M - m₁) * a₁
      let a₂' := (h * g) ^ (M - m₂) * a₂
      have hxf_eq : Quot.mk (RingLocRel R (h * f)) (a₁, m₁) =
          Quot.mk (RingLocRel R (h * f)) (a₁', M) := by
        have hM : m₁ + (M - m₁) = M := Nat.add_sub_of_le (Nat.le_max_left m₁ m₂)
        rw [ringLoc_scale (h * f) a₁ m₁ (M - m₁), hM]
      have hxg_eq : Quot.mk (RingLocRel R (h * g)) (a₂, m₂) =
          Quot.mk (RingLocRel R (h * g)) (a₂', M) := by
        have hM : m₂ + (M - m₂) = M := Nat.add_sub_of_le (Nat.le_max_right m₁ m₂)
        rw [ringLoc_scale (h * g) a₂ m₂ (M - m₂), hM]
      rw [hxf_eq, hxg_eq] at hcompat ⊢
      dsimp only at hcompat
      rw [ringLocRes_isRingLocMap hfgf 1 g (by rw [pow_one_r, mul_comm g, mul_assoc]) a₁' M,
          ringLocRes_isRingLocMap hfgg 1 f
            (by rw [pow_one_r]; ac_rfl) a₂' M] at hcompat
      rcases (ringLoc_eq_iff (h * (f * g)) _ _).mp hcompat with ⟨n, hn⟩
      simp only [Nat.one_mul] at hn
      let L := n + M
      let N := L + M
      let b₁ := (h * f) ^ L * a₁'
      let b₂ := (h * g) ^ L * a₂'
      have hb1_eq : Quot.mk (RingLocRel R (h * f)) (a₁', M) =
          Quot.mk (RingLocRel R (h * f)) (b₁, N) := by
        have hN : M + L = N := Nat.add_comm M L
        rw [ringLoc_scale (h * f) a₁' M L, hN]
      have hb2_eq : Quot.mk (RingLocRel R (h * g)) (a₂', M) =
          Quot.mk (RingLocRel R (h * g)) (b₂, N) := by
        have hN : M + L = N := Nat.add_comm M L
        rw [ringLoc_scale (h * g) a₂' M L, hN]
      have hmatch : g ^ N * b₁ = f ^ N * b₂ := by
        have hsub0 : g ^ N * b₁ - f ^ N * b₂ = 0 := by
          have hlhs : (h * (f * g)) ^ n *
              ((h * (f * g)) ^ M * (g ^ M * a₁') - (h * (f * g)) ^ M * (f ^ M * a₂')) =
              g ^ N * b₁ - f ^ N * b₂ := by
            rw [← mul_sub_r, ← mul_assoc, ← pow_add_r]
            change (h * (f * g)) ^ L * (g ^ M * a₁' - f ^ M * a₂') = _
            rw [mul_sub_r, mul_pow_r, mul_pow_r]
            have h1 : h ^ L * (f ^ L * g ^ L) * (g ^ M * a₁') = g ^ N * b₁ := by
              change _ = g ^ (L + M) * ((h * f) ^ L * a₁')
              rw [pow_add_r g L M, mul_pow_r]; ac_rfl
            have h2 : h ^ L * (f ^ L * g ^ L) * (f ^ M * a₂') = f ^ N * b₂ := by
              change _ = f ^ (L + M) * ((h * g) ^ L * a₂')
              rw [pow_add_r f L M, mul_pow_r]; ac_rfl
            rw [h1, h2]
          rw [← hlhs]; exact hn
        calc g ^ N * b₁ = (g ^ N * b₁ - f ^ N * b₂) + f ^ N * b₂ := by
              rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
          _ = f ^ N * b₂ := by rw [hsub0, zero_add]
      rcases ringLoc_binary_cover_pow hcov N with ⟨e, A, B, hAB⟩
      refine ⟨Quot.mk (RingLocRel R h) (A * b₁ + B * b₂, N + e), ?_, ?_⟩
      · intro hf
        dsimp only
        rw [ringLocRes_isRingLocMap hf 1 f (by rw [pow_one_r, mul_comm]) (A * b₁ + B * b₂) (N + e),
            hb1_eq]
        simp only [Nat.one_mul]
        apply Quot.sound
        refine ⟨0, ?_⟩
        rw [pow_zero_r, one_mul]
        have hcal : (h * f) ^ N * (f ^ (N + e) * (A * b₁ + B * b₂)) - (h * f) ^ (N + e) * b₁ =
            h ^ N * f ^ (N + e) * ((A * f ^ N + B * g ^ N - h ^ e) * b₁) := by
          rw [mul_pow_r, mul_pow_r, pow_add_r h N e, mul_add, mul_add, sub_mul_r, add_mul,
              mul_sub_r, mul_add]
          have h1 : h ^ N * f ^ N * (f ^ (N + e) * (A * b₁)) =
              h ^ N * f ^ (N + e) * (A * f ^ N * b₁) := by ac_rfl
          have h2 : h ^ N * f ^ N * (f ^ (N + e) * (B * b₂)) =
              h ^ N * f ^ (N + e) * (B * g ^ N * b₁) := by
            calc h ^ N * f ^ N * (f ^ (N + e) * (B * b₂))
                = h ^ N * f ^ (N + e) * B * (f ^ N * b₂) := by ac_rfl
              _ = h ^ N * f ^ (N + e) * B * (g ^ N * b₁) := by rw [← hmatch]
              _ = h ^ N * f ^ (N + e) * (B * g ^ N * b₁) := by ac_rfl
          have h3 : h ^ N * h ^ e * f ^ (N + e) * b₁ =
              h ^ N * f ^ (N + e) * (h ^ e * b₁) := by ac_rfl
          rw [h1, h2, h3]
        rw [hcal, hAB, sub_self_r, zero_mul, mul_zero]
      · intro hg
        dsimp only
        rw [ringLocRes_isRingLocMap hg 1 g (by rw [pow_one_r, mul_comm]) (A * b₁ + B * b₂) (N + e),
            hb2_eq]
        simp only [Nat.one_mul]
        apply Quot.sound
        refine ⟨0, ?_⟩
        rw [pow_zero_r, one_mul]
        have hcal : (h * g) ^ N * (g ^ (N + e) * (A * b₁ + B * b₂)) - (h * g) ^ (N + e) * b₂ =
            h ^ N * g ^ (N + e) * ((A * f ^ N + B * g ^ N - h ^ e) * b₂) := by
          rw [mul_pow_r, mul_pow_r, pow_add_r h N e, mul_add, mul_add, sub_mul_r, add_mul,
              mul_sub_r, mul_add]
          have h1 : h ^ N * g ^ N * (g ^ (N + e) * (A * b₁)) =
              h ^ N * g ^ (N + e) * (A * f ^ N * b₂) := by
            calc h ^ N * g ^ N * (g ^ (N + e) * (A * b₁))
                = h ^ N * g ^ (N + e) * A * (g ^ N * b₁) := by ac_rfl
              _ = h ^ N * g ^ (N + e) * A * (f ^ N * b₂) := by rw [hmatch]
              _ = h ^ N * g ^ (N + e) * (A * f ^ N * b₂) := by ac_rfl
          have h2 : h ^ N * g ^ N * (g ^ (N + e) * (B * b₂)) =
              h ^ N * g ^ (N + e) * (B * g ^ N * b₂) := by ac_rfl
          have h3 : h ^ N * h ^ e * g ^ (N + e) * b₂ =
              h ^ N * g ^ (N + e) * (h ^ e * b₂) := by ac_rfl
          rw [h1, h2, h3]
        rw [hcal, hAB, sub_self_r, zero_mul, mul_zero]

/-! ### Part 8: Main Theorem -/

private theorem solution :
    ∀ (R : Type) [CommRing R],
      (∀ (h f : R) (fs : List R), IsZariskiCover h (f :: fs) →
        ∃ u v : R, IsZariskiCover h [u, v] ∧ DistLe (h * u) (h * f) ∧ IsZariskiCover (h * v) fs) ∧
      (∀ (F : ZariskiPresheaf R) (h f g : R),
        SatisfiesCechOn F h [f, g] ↔ IsBinaryPullbackSquare F h f g) ∧
      (∀ (F : ZariskiPresheaf R),
        SatisfiesCechDescent F ↔ SatisfiesBinaryZariskiDescent F) ∧
      (∃ (F : ZariskiPresheaf R),
        (∀ h f g : R, IsZariskiCover h [f, g] → IsBinaryPullbackSquare F h f g) ∧
        ¬ SatisfiesEmptyCover F ∧ ¬ SatisfiesCechDescent F) ∧
      (∃ (res : ∀ {g f : R}, DistLe g f → RingLoc R f → RingLoc R g)
         (res_id : ∀ (f : R) (h : DistLe f f) (x : RingLoc R f), res h x = x)
         (res_comp : ∀ {h g f : R} (hg : DistLe h g) (gf : DistLe g f) (hf : DistLe h f)
           (x : RingLoc R f), res hg (res gf x) = res hf x),
        let F : ZariskiPresheaf R := ⟨RingLoc R, res, res_id, res_comp⟩
        (∀ (g f : R) (hgf : DistLe g f), IsRingLocMap R g f (res hgf)) ∧
        SatisfiesBinaryZariskiDescent F ∧
        SatisfiesCechDescent F) := by
  intro R _
  refine ⟨binary_factorization, cech2_iff_binaryPullback, cechDescent_iff_binaryDescent,
    emptyCover_necessary R, ?_⟩
  refine ⟨@ringLocRes R _, @ringLocRes_id R _, @ringLocRes_comp R _,
    fun g f hgf => @ringLocRes_isRingLocMap R _ g f hgf,
    @ringLoc_satisfiesBinary R _,
    cechDescent_of_binaryDescent _ (@ringLoc_satisfiesBinary R _)⟩

end

end OMA.S_mo_445640

theorem OMA.solution : type_of% @OMA.S_mo_445640.main := OMA.S_mo_445640.solution
