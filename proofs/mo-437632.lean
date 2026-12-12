import OMAStatements.S_mo_437632
import Mathlib

-- Credit: @pankajarm

open scoped NNReal
open CategoryTheory CategoryTheory.Limits

namespace OMA.X178B

open OMA.S_mo_437632

theorem coord_le {d : ℕ} (x y : Orthant d) (i : Fin d) :
    |((x i : ℝ) - (y i : ℝ))| ≤ dist x y := by
  have := dist_le_pi_dist x y i
  rwa [NNReal.dist_eq] at this

theorem dist_le_of {d : ℕ} (x y : Orthant d) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ i, |((x i : ℝ) - (y i : ℝ))| ≤ r) : dist x y ≤ r := by
  rw [dist_pi_le_iff hr]
  intro i
  rw [NNReal.dist_eq]
  exact h i

theorem floor_close (a b : ℝ≥0) (r : ℝ) (M : ℕ) (h : |(a : ℝ) - b| ≤ r) (hM : r + 1 ≤ M) :
    |((⌊(a : ℝ)⌋₊ : ℤ) - (⌊(b : ℝ)⌋₊ : ℤ))| ≤ (M : ℤ) := by
  have ha1 := Nat.floor_le (NNReal.coe_nonneg a)
  have ha2 := Nat.lt_floor_add_one (a : ℝ)
  have hb1 := Nat.floor_le (NNReal.coe_nonneg b)
  have hb2 := Nat.lt_floor_add_one (b : ℝ)
  rw [abs_le] at h ⊢
  obtain ⟨h1, h2⟩ := h
  constructor
  · have : (-(M : ℝ)) ≤ ((⌊(a : ℝ)⌋₊ : ℝ) - (⌊(b : ℝ)⌋₊ : ℝ)) := by linarith
    exact_mod_cast this
  · have : ((⌊(a : ℝ)⌋₊ : ℝ) - (⌊(b : ℝ)⌋₊ : ℝ)) ≤ (M : ℝ) := by linarith
    exact_mod_cast this

/-- Packing bound for sets inside a ball. -/
theorem packing_ball {d : ℕ} (S : Orthant d → Prop) (x : Orthant d) (r : ℝ) (M : ℕ)
    (hS : ∀ y, S y → dist y x ≤ r) (hM : r + 1 ≤ M) (k : ℕ) (hk : Packing S k) :
    k ≤ (2 * M + 1) ^ d := by
  obtain ⟨a, haS, hinj⟩ := hk
  let g : Fin k → (Fin d → ℤ) := fun j i => (cell (a j) i : ℤ) - (cell x i : ℤ)
  have ginj : Function.Injective g := by
    intro j j' hj
    by_contra hne
    apply hinj j j' hne
    funext i
    have := congrFun hj i
    simp only [g] at this
    have : (cell (a j) i : ℤ) = cell (a j') i := by linarith
    exact_mod_cast this
  have gmem : ∀ j, g j ∈ Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(M : ℤ)) M) := by
    intro j
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc, ← abs_le]
    exact floor_close (a j i) (x i) r M ((coord_le _ _ i).trans (hS _ (haS j))) hM
  have := Finset.card_le_card_of_injOn g (s := Finset.univ)
    (t := Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(M : ℤ)) M))
    (fun j _ => gmem j) (fun j _ j' _ h => ginj h)
  simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_piFinset, Int.card_Icc,
    Finset.prod_const] at this
  convert this using 2
  omega

theorem capacity_exists {d : ℕ} (S : Orthant d → Prop) (B : ℕ)
    (hB : ∀ k, Packing S k → k ≤ B) : ∃ m, Capacity S m ∧ m ≤ B := by
  have hne : ({k | Packing S k} : Set ℕ).Nonempty :=
    ⟨0, ⟨Fin.elim0, fun j => j.elim0, fun i => i.elim0⟩⟩
  have hbdd : BddAbove ({k | Packing S k} : Set ℕ) := ⟨B, fun k hk => hB k hk⟩
  refine ⟨sSup {k | Packing S k}, ⟨Nat.sSup_mem hne hbdd, fun k hk => le_csSup hbdd hk⟩, ?_⟩
  exact hB _ (Nat.sSup_mem hne hbdd)

theorem walk_dist {X : Type*} [PseudoMetricSpace X] (F : X → X → Prop) (R : ℝ≥0)
    (hF : ∀ x y, F x y → dist x y ≤ R) (x : X) :
    ∀ n y, Walk F n x y → dist y x ≤ n * R := by
  intro n
  induction n with
  | zero => intro y h; simp only [Walk] at h; subst h; simp
  | succ n ih =>
    intro y ⟨z, hz, hzy⟩
    have := ih z hz
    have := hF z y hzy
    calc dist y x ≤ dist y z + dist z x := dist_triangle _ _ _
      _ ≤ R + n * R := by rw [dist_comm] at this; linarith
      _ = ((n + 1 : ℕ) : ℝ) * R := by push_cast; ring

/-- Upper bound: cells bounded by N. -/
theorem packing_box {d : ℕ} (S : Orthant d → Prop) (N : ℕ)
    (hS : ∀ y, S y → ∀ i, (y i : ℝ) ≤ N) (k : ℕ) (hk : Packing S k) : k ≤ (N + 1) ^ d := by
  obtain ⟨a, haS, hinj⟩ := hk
  let g : Fin k → (Fin d → Fin (N + 1)) := fun j i =>
    ⟨cell (a j) i, by
      have := hS _ (haS j) i
      have : cell (a j) i ≤ N := by
        unfold cell; exact Nat.floor_le_of_le this
      omega⟩
  have ginj : Function.Injective g := by
    intro j j' hj
    by_contra hne
    apply hinj j j' hne
    funext i
    have := congrFun hj i
    simp only [g, Fin.mk.injEq] at this
    exact this
  have := Fintype.card_le_of_injective g ginj
  simpa using this


theorem gauge_dist {d : ℕ} (x y : Orthant d) (h : gauge x y) : dist x y ≤ 1 := by
  apply dist_le_of _ _ _ zero_le_one
  intro i
  have hc := congrFun h i
  simp only [cell] at hc
  have ha1 := Nat.floor_le (NNReal.coe_nonneg (x i))
  have ha2 := Nat.lt_floor_add_one ((x i : ℝ))
  have hb1 := Nat.floor_le (NNReal.coe_nonneg (y i))
  have hb2 := Nat.lt_floor_add_one ((y i : ℝ))
  rw [hc] at ha1 ha2
  rw [abs_le]; constructor <;> linarith

theorem uniformGauge (d : ℕ) : UniformGauge d := by
  refine ⟨⟨1, fun x y h => by simpa using gauge_dist x y h⟩, ?_⟩
  rintro F ⟨R, hR⟩ 
  refine ⟨(2 * (⌈(R : ℝ)⌉₊ + 2) + 1) ^ d, fun x k => ⟨?_, ?_⟩⟩
  · intro hk
    apply packing_ball _ x ((R : ℝ) + 1) _ _ _ k hk
    · rintro y ⟨z, hxz, hzy⟩
      have h1 := gauge_dist x z hxz
      have h2 := hR z y hzy
      calc dist y x ≤ dist y z + dist z x := dist_triangle _ _ _
        _ ≤ R + 1 := by rw [dist_comm y z, dist_comm z x]; linarith
    · have := Nat.le_ceil (R : ℝ); push_cast; linarith
  · intro hk
    apply packing_ball _ x ((R : ℝ) + 1) _ _ _ k hk
    · rintro y ⟨z, hxz, hzy⟩
      have h1 := gauge_dist x z hxz
      have h2 := hR y z hzy
      calc dist y x ≤ dist y z + dist z x := dist_triangle _ _ _
        _ ≤ R + 1 := by rw [dist_comm z x]; linarith
    · have := Nat.le_ceil (R : ℝ); push_cast; linarith

theorem walk_box {d : ℕ} : ∀ (n : ℕ) (y : Orthant d), (∀ i, (y i : ℝ) ≤ n) →
    Walk (fun x y : Orthant d => dist x y ≤ 1) n 0 y := by
  intro n
  induction n with
  | zero =>
    intro y hy
    show y = 0
    funext i
    have := hy i
    have h0 := NNReal.coe_nonneg (y i)
    simp only [Nat.cast_zero] at this
    exact NNReal.coe_eq_zero.mp (le_antisymm this h0)
  | succ n ih =>
    intro y hy
    refine ⟨fun i => min (y i) (n : ℝ≥0), ih _ ?_, ?_⟩
    · intro i; simp
    · apply dist_le_of _ _ _ zero_le_one
      intro i
      have := hy i
      simp only [NNReal.coe_min, NNReal.coe_natCast]
      push_cast at this
      rw [abs_le]
      constructor
      · rcases min_cases (y i : ℝ) (n : ℝ) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> linarith
      · have := min_le_left (y i : ℝ) (n : ℝ)
        have : (n : ℝ) - y i ≤ 0 ∨ True := Or.inr trivial
        rcases min_cases (y i : ℝ) (n : ℝ) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> linarith

theorem walk_box' {d : ℕ} (n : ℕ) (y : Orthant d)
    (h : Walk (fun x y : Orthant d => dist x y ≤ 1) n 0 y) : ∀ i, (y i : ℝ) ≤ n := by
  have := walk_dist (fun x y : Orthant d => dist x y ≤ 1) 1 (fun x y h => by simpa using h) 0 n y h
  intro i
  have h2 := (coord_le y 0 i).trans this
  simp only [Pi.zero_apply, NNReal.coe_zero, sub_zero, NNReal.coe_one, mul_one] at h2
  exact (le_abs_self _).trans h2

theorem growthType (d : ℕ) : GrowthType d (fun n => (n + 1) ^ d) := by
  constructor
  · refine ⟨fun x y => dist x y ≤ 1, ⟨1, fun x y h => by simpa using h⟩, 0, fun n => ⟨?_, ?_⟩⟩
    · let e : Fin ((n + 1) ^ d) ≃ (Fin d → Fin (n + 1)) := finFunctionFinEquiv.symm
      refine ⟨fun j i => (((e j i : ℕ)) : ℝ≥0), fun j => walk_box n _ ?_, ?_⟩
      · intro i; simp only [NNReal.coe_natCast]; exact_mod_cast Nat.lt_succ_iff.mp (e j i).2
      · intro j j' hne hg
        apply hne
        apply e.injective
        funext i
        have := congrFun hg i
        simp only [cell, NNReal.coe_natCast, Nat.floor_natCast] at this
        exact Fin.ext this
    · intro k hk
      exact packing_box _ n (fun y hy => walk_box' n y hy) k hk
  · rintro F ⟨R, hR⟩ x
    have hcap : ∀ n, ∃ m, Capacity (Walk F n x) m ∧ m ≤ (2 * (n * ⌈(R : ℝ)⌉₊ + 1) + 1) ^ d := by
      intro n
      apply capacity_exists
      intro k hk
      apply packing_ball _ x (n * R) _ (walk_dist F R hR x n) _ k hk
      have := Nat.le_ceil (R : ℝ)
      push_cast
      have : (n : ℝ) * R ≤ n * ⌈(R : ℝ)⌉₊ := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg n)
      linarith
    choose f hf1 hf2 using hcap
    refine ⟨f, hf1, 2 * ⌈(R : ℝ)⌉₊ + 3, by omega, fun n => ?_⟩
    set K := ⌈(R : ℝ)⌉₊
    calc f n ≤ (2 * (n * K + 1) + 1) ^ d := hf2 n
      _ ≤ ((2 * K + 3) * n + (2 * K + 3) + 1) ^ d := by
          apply Nat.pow_le_pow_left; nlinarith
      _ ≤ (2 * K + 3) * ((2 * K + 3) * n + (2 * K + 3) + 1) ^ d + (2 * K + 3) := by
          nlinarith [Nat.zero_le (((2 * K + 3) * n + (2 * K + 3) + 1) ^ d)]

theorem notDom : ¬ Dominated (fun n => (n + 1) ^ 2) (fun n => n + 1) := by
  rintro ⟨C, hC, h⟩
  have := h (C * C + 2 * C)
  simp only at this
  nlinarith


theorem nn_dist (a b : ℝ≥0) : dist a b = |(a : ℝ) - b| := NNReal.dist_eq a b

theorem coarse_proj : Coarse (0 : Orthant 2) 0 projection := by
  constructor
  · intro R
    refine ⟨2 * R, fun x y h => ?_⟩
    have h0 := (coord_le x y 0).trans h
    have h1 := (coord_le x y 1).trans h
    rw [nn_dist]
    simp only [projection, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat]
    rw [abs_le] at h0 h1 ⊢
    constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]
  · intro R
    refine ⟨R, fun x h => ?_⟩
    rw [nn_dist] at h
    simp only [projection, NNReal.coe_add, NNReal.coe_zero, sub_zero] at h
    apply dist_le_of _ _ _ R.2
    intro i
    have h0 := NNReal.coe_nonneg (x 0)
    have h1 := NNReal.coe_nonneg (x 1)
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ (x 0 : ℝ) + x 1)] at h
    simp only [Pi.zero_apply, NNReal.coe_zero, sub_zero]
    rw [abs_of_nonneg (NNReal.coe_nonneg _)]
    fin_cases i <;> simp <;> linarith

theorem coarse_incl : Coarse (0 : ℝ≥0) 0 includeRay := by
  constructor
  · intro R
    refine ⟨R, fun x y h => ?_⟩
    apply dist_le_of _ _ _ R.2
    intro i
    rw [nn_dist] at h
    fin_cases i <;> simp [includeRay, h]
  · intro R
    refine ⟨R, fun x h => ?_⟩
    have := (coord_le (includeRay x) 0 0).trans h
    rw [nn_dist]
    simpa [includeRay] using this

theorem sqrt_part (u v r : ℝ≥0) :
    ((u : ℝ)^2 + (v : ℝ)^2 = (r : ℝ)^2) ↔ Real.sqrt ((u : ℝ)^2 + (v : ℝ)^2) = (r : ℝ) := by
  constructor
  · intro h; rw [h, Real.sqrt_sq (NNReal.coe_nonneg r)]
  · intro h
    rw [← h, Real.sq_sqrt (by positivity)]

theorem cyl_le {X : Type*} (p : X → ℝ≥0) (z : Cylinder p) (i : Fin 2) :
    (z.1.2 i : ℝ) ≤ p z.1.1 := by
  have h := z.2
  have h0 := NNReal.coe_nonneg (z.1.2 0)
  have h1 := NNReal.coe_nonneg (z.1.2 1)
  have hp := NNReal.coe_nonneg (p z.1.1)
  fin_cases i <;> simp <;> nlinarith

theorem cyl_dist {X : Type*} [PseudoMetricSpace X] (p : X → ℝ≥0) (z w : Cylinder p) :
    dist z w = max (dist z.1.1 w.1.1) (dist z.1.2 w.1.2) := rfl

theorem homotopy_ray : Homotopy (0 : ℝ≥0) 0 id (projection ∘ includeRay) id := by
  refine ⟨fun z => z.1.1, ⟨fun R => ⟨R, fun z w h => ?_⟩, fun R => ⟨R, fun z h => ?_⟩⟩,
    fun x => ?_, fun x => rfl⟩
  · rw [cyl_dist] at h; exact (le_max_left _ _).trans h
  · rw [cyl_dist]
    apply max_le
    · simpa [firstEnd] using h
    · apply dist_le_of _ _ _ R.2
      intro i
      have := cyl_le id z i
      rw [nn_dist] at h
      simp only [id, NNReal.coe_zero, sub_zero] at h this
      rw [abs_of_nonneg (NNReal.coe_nonneg _)] at h
      have h2 := NNReal.coe_nonneg (z.1.2 i)
      have e : ((firstEnd id (0 : ℝ≥0)).1.2 i) = 0 := by
        fin_cases i <;> simp [firstEnd]
      rw [e, NNReal.coe_zero, sub_zero, abs_of_nonneg h2]
      exact le_trans this h
  · simp [firstEnd, projection, includeRay]

noncomputable def Hq (z : Cylinder projection) : Orthant 2 :=
  ![z.1.1 0 + min (z.1.1 1) (z.1.2 1), z.1.1 1 - min (z.1.1 1) (z.1.2 1)]

theorem Hq_proj (z : Cylinder projection) : projection (Hq z) = projection z.1.1 := by
  simp only [projection, Hq, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [add_assoc, add_tsub_cancel_of_le (min_le_left _ _)]

theorem Hq_coarse : Coarse (firstEnd projection 0) 0 Hq := by
  constructor
  · intro R
    refine ⟨2 * R, fun z w h => ?_⟩
    rw [cyl_dist] at h
    have hx0 := (coord_le z.1.1 w.1.1 0).trans ((le_max_left _ _).trans h)
    have hx1 := (coord_le z.1.1 w.1.1 1).trans ((le_max_left _ _).trans h)
    have hw1 := (coord_le z.1.2 w.1.2 1).trans ((le_max_right _ _).trans h)
    have hm := abs_min_sub_min_le_max (z.1.1 1 : ℝ) (z.1.2 1) (w.1.1 1) (w.1.2 1)
    have hm' : |min (z.1.1 1 : ℝ) (z.1.2 1) - min (w.1.1 1 : ℝ) (w.1.2 1)| ≤ R :=
      hm.trans (max_le hx1 hw1)
    have hR := R.2
    apply dist_le_of _ _ _ (by positivity)
    intro i
    rw [abs_le] at hx0 hx1 hm'
    fin_cases i
    · simp only [Hq, Fin.zero_eta, Matrix.cons_val_zero, NNReal.coe_add, NNReal.coe_min,
        NNReal.coe_mul, NNReal.coe_ofNat]
      rw [abs_le]; constructor <;> linarith [hx0.1, hx0.2, hm'.1, hm'.2]
    · simp only [Hq, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
        NNReal.coe_sub (min_le_left _ _), NNReal.coe_min, NNReal.coe_mul, NNReal.coe_ofNat]
      rw [abs_le]; constructor <;> linarith [hx1.1, hx1.2, hm'.1, hm'.2]
  · intro R
    refine ⟨2 * R, fun z h => ?_⟩
    have hR := R.2
    have h0 := (coord_le (Hq z) 0 0).trans h
    have h1 := (coord_le (Hq z) 0 1).trans h
    simp only [Pi.zero_apply, NNReal.coe_zero, sub_zero] at h0 h1
    rw [abs_of_nonneg (NNReal.coe_nonneg _)] at h0 h1
    have hp : (projection z.1.1 : ℝ) ≤ 2 * R := by
      rw [← Hq_proj]
      simp only [projection, NNReal.coe_add]
      linarith
    have hz0 := NNReal.coe_nonneg (z.1.1 0)
    have hz1 := NNReal.coe_nonneg (z.1.1 1)
    have hpe : (projection z.1.1 : ℝ) = z.1.1 0 + z.1.1 1 := by simp [projection]
    rw [cyl_dist]
    apply max_le
    · apply dist_le_of _ _ _ (by positivity)
      intro i
      have : (firstEnd projection 0).1.1 = 0 := rfl
      rw [this]
      simp only [Pi.zero_apply, NNReal.coe_zero, sub_zero]
      rw [abs_of_nonneg (NNReal.coe_nonneg _)]
      push_cast
      fin_cases i <;> simp <;> linarith
    · apply dist_le_of _ _ _ (by positivity)
      intro i
      have e : (firstEnd projection 0).1.2 i = 0 := by
        fin_cases i <;> simp [firstEnd, projection]
      rw [e, NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)]
      have := cyl_le projection z i
      push_cast
      linarith

theorem homotopy_quad : ∃ H : Cylinder projection → Orthant 2,
      Coarse (firstEnd projection 0) 0 H ∧
      (∀ x, H (firstEnd projection x) = x) ∧
      (∀ x, H (lastEnd projection x) = includeRay (projection x)) ∧
      (∀ (r u v : ℝ≥0) (h : (u : ℝ)^2 + (v : ℝ)^2 = (projection (includeRay r) : ℝ)^2),
        H ⟨(includeRay r, ![u, v]), by simpa using h⟩ = includeRay r) ∧
      (∀ z, projection (H z) = projection z.1.1) := by
  refine ⟨Hq, Hq_coarse, fun x => ?_, fun x => ?_, fun r u v h => ?_, Hq_proj⟩
  · funext i; fin_cases i <;> simp [Hq, firstEnd]
  · funext i; fin_cases i <;> simp [Hq, lastEnd, includeRay, projection]
  · funext i; fin_cases i <;> simp [Hq, includeRay]


theorem iter_shift {d : ℕ} (n : ℕ) (x : Orthant d) :
    (fun y : Orthant d => fun i => y i + 1)^[n] x = fun i => x i + n := by
  induction n with
  | zero => funext i; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext i; push_cast; ring

theorem flasque (d : ℕ) (hd : 0 < d) : Flasque (0 : Orthant d) := by
  refine ⟨fun y i => y i + 1, ⟨fun R => ⟨R, fun x y h => ?_⟩, fun R => ⟨R, fun x h => ?_⟩⟩,
    ⟨1, fun x => ?_⟩, ?_, ?_⟩
  · apply dist_le_of _ _ _ R.2
    intro i
    have := (coord_le x y i).trans h
    push_cast
    simpa using this
  · apply dist_le_of _ _ _ R.2
    intro i
    have := (coord_le _ _ i).trans h
    simp only [Pi.zero_apply, NNReal.coe_zero, sub_zero, NNReal.coe_add, NNReal.coe_one] at this ⊢
    rw [abs_of_nonneg (NNReal.coe_nonneg _)]
    rw [abs_of_nonneg (by positivity)] at this
    exact le_trans (le_add_of_nonneg_right zero_le_one) this
  · apply dist_le_of _ _ _ zero_le_one
    intro i; simp
  · rintro F ⟨R, hR⟩
    refine ⟨R, ?_⟩
    rintro x y ⟨n, a, b, hab, rfl, rfl⟩
    rw [iter_shift, iter_shift]
    apply dist_le_of _ _ _ R.2
    intro i
    have := (coord_le a b i).trans (hR a b hab)
    push_cast
    simpa using this
  · rintro B ⟨R, hR⟩
    refine ⟨⌈(R : ℝ)⌉₊ + 1, fun x hx => ?_⟩
    have h1 := hR _ hx
    rw [iter_shift] at h1
    have h2 := (coord_le _ (0 : Orthant d) ⟨0, hd⟩).trans h1
    simp only [Pi.zero_apply, NNReal.coe_zero, sub_zero, NNReal.coe_add, NNReal.coe_natCast] at h2
    rw [abs_of_nonneg (by positivity)] at h2
    have := Nat.le_ceil (R : ℝ)
    have := NNReal.coe_nonneg (x ⟨0, hd⟩)
    push_cast at h2
    linarith

theorem iso1 : ∃ e : Orthant 1 ≃ᵢ ℝ≥0, e 0 = 0 :=
  ⟨IsometryEquiv.funUnique (Fin 1) ℝ≥0, by simp⟩

theorem motive_zero {C D T : Type 2} [Category.{1} C] [Category.{1} D] [Category.{1} T]
    [HasZeroMorphisms T] (P : MotivicPresentation C D T) (X : Type) [MetricSpace X] (o : X)
    (hX : Flasque o) : IsZero (motive P X) := by
  have hL : IsInitial (P.L.obj (P.y X)) := by
    have hu : ∀ A : D, Unique (P.y X ⟶ P.R.obj A) := fun A =>
      haveI : Unique (P.e ⟶ P.R.obj A) :=
        ⟨⟨P.emptyInitial.to _⟩, fun f => P.emptyInitial.hom_ext _ _⟩
      (Equiv.ofBijective _ (P.localAt X o hX A)).unique
    refine IsInitial.ofUniqueHom (fun A => (P.reflectAdj.homEquiv _ _).symm default)
      (fun A m => ?_)
    apply (P.reflectAdj.homEquiv _ _).injective
    rw [Equiv.apply_symm_apply]
    exact (hu A).uniq _
  have : PreservesColimitsOfSize P.suspension := P.stableAdj.leftAdjoint_preservesColimits
  exact (hL.isInitialObj P.suspension).isZero

end OMA.X178B

theorem OMA.solution : type_of% @OMA.S_mo_437632.main := by
  have g1 : OMA.S_mo_437632.GrowthType 1 (fun n => n + 1) := by
    simpa using OMA.X178B.growthType 1
  have g2 := OMA.X178B.growthType 2
  refine ⟨OMA.X178B.uniformGauge 1, OMA.X178B.uniformGauge 2, g1, g2, OMA.X178B.notDom,
    OMA.X178B.coarse_proj, OMA.X178B.coarse_incl, OMA.X178B.sqrt_part,
    OMA.X178B.homotopy_ray, OMA.X178B.homotopy_quad, OMA.X178B.flasque 1 (by norm_num),
    OMA.X178B.flasque 2 (by norm_num), OMA.X178B.iso1, ?_⟩
  intro C D T _ _ _ _ P
  have z1 := OMA.X178B.motive_zero P _ (0 : OMA.S_mo_437632.Orthant 1)
    (OMA.X178B.flasque 1 (by norm_num))
  have z2 := OMA.X178B.motive_zero P _ (0 : OMA.S_mo_437632.Orthant 2)
    (OMA.X178B.flasque 2 (by norm_num))
  refine ⟨z1, z2, ⟨z1.iso z2⟩, ?_⟩
  rintro ⟨test, hiso, htest⟩
  have a1 := htest 1 (by norm_num) _ g1
  have a2 := htest 2 (by norm_num) _ g2
  have d1 : OMA.S_mo_437632.Dominated (fun n => n + 1) (fun n => n + 1) :=
    ⟨1, le_rfl, fun n => by simp only [one_mul]; omega⟩
  have := hiso _ _ (z1.iso z2)
  exact OMA.X178B.notDom (a2.mp (this.mp (a1.mpr d1)))
