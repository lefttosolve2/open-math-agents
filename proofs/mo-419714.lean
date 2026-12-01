import OMAStatements.S_mo_419714

namespace RowMatching
open OMA.S_mo_419714
variable {n a b k : ℕ}

private theorem margin_eq {m : ℕ} (s : Fin n → Fin m) (u : Fin m) :
    margin s u = ∑ x, if s x = u then 1 else 0 := by
  simp only [margin, Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter]

private def counts (s : Fin n → Fin a) (t : Fin n → Fin b) (p : Equiv.Perm (Fin n))
    (u : Fin a) (v : Fin b) : ℕ :=
  ∑ x, if s x = u then (if t (p x) = v then 1 else 0) else 0

private theorem counts_feasible (s : Fin n → Fin a) (t : Fin n → Fin b)
    (p : Equiv.Perm (Fin n)) : feasible s t (counts s t p) := by
  constructor
  · intro u
    rw [margin_eq]
    unfold counts
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : s x = u <;> simp [h]
  · intro v
    rw [margin_eq]
    unfold counts
    rw [Finset.sum_comm]
    simpa using Equiv.sum_comp p (fun x => if t x = v then (1 : ℕ) else 0)

private theorem counts_total (s : Fin n → Fin a) (t : Fin n → Fin b)
    (p : Equiv.Perm (Fin n)) (w : Fin a → Fin b → ℝ) :
    (∑ u, ∑ v, (counts s t p u v : ℝ) * w u v) = ∑ x, w (s x) (t (p x)) := by
  classical
  unfold counts
  simp only [Nat.cast_sum, Finset.sum_mul]
  calc
    _ = ∑ x : Fin n, ∑ u : Fin a, ∑ v : Fin b,
        ((if s x = u then (if t (p x) = v then 1 else 0) else 0 : ℕ) : ℝ) * w u v := by
          simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin b)) (t := Finset.univ (α := Fin n))]
          rw [Finset.sum_comm]
    _ = _ := by simp [ite_mul, apply_ite]

/-- Split each row class into labeled slots with the prescribed sizes. -/
private noncomputable def slots {m q : ℕ} (s : Fin n → Fin m) (T : Fin m → Fin q → ℕ)
    (h : ∀ u, ∑ v, T u v = margin s u) :
    Fin n ≃ Σ u : Fin m, Σ v : Fin q, Fin (T u v) :=
  (Equiv.sigmaFiberEquiv s).symm.trans (Equiv.sigmaCongrRight fun u =>
    Fintype.equivOfCardEq (by simpa [margin] using (h u).symm))

private theorem slots_tag {m q : ℕ} (s : Fin n → Fin m) (T : Fin m → Fin q → ℕ)
    (h : ∀ u, ∑ v, T u v = margin s u) (x : Fin n) :
    (slots s T h x).1 = s x := rfl

private def swapSlots (T : Fin a → Fin b → ℕ) :
    (Σ u : Fin a, Σ v : Fin b, Fin (T u v)) ≃
      Σ v : Fin b, Σ u : Fin a, Fin (T u v) where
  toFun x := ⟨x.2.1, x.1, x.2.2⟩
  invFun x := ⟨x.2.1, x.1, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem realize (s : Fin n → Fin a) (t : Fin n → Fin b)
    (T : Fin a → Fin b → ℕ) (h : feasible s t T) :
    ∃ p : Equiv.Perm (Fin n), ∀ w : Fin a → Fin b → ℝ,
      (∑ x, w (s x) (t (p x))) = ∑ u, ∑ v, (T u v : ℝ) * w u v := by
  let left := slots s T h.1
  let right := slots t (fun v u => T u v) h.2
  let p := (left.trans (swapSlots T)).trans right.symm
  refine ⟨p, fun w => ?_⟩
  have ht (x : Fin n) : t (p x) = (left x).2.1 := by
    change (right (right.symm (swapSlots T (left x)))).1 = _
    rw [Equiv.apply_symm_apply]
    rfl
  calc
    _ = ∑ x, w (left x).1 (left x).2.1 := by simp_rw [ht]; rfl
    _ = ∑ z : (Σ u : Fin a, Σ v : Fin b, Fin (T u v)), w z.1 z.2.1 :=
      left.sum_comp (fun z => w z.1 z.2.1)
    _ = _ := by simp [Fintype.sum_sigma]

private theorem labels {m N : ℕ} (d : Fin m → ℕ) (h : ∑ i, d i = N) :
    ∃ s : Fin N → Fin m, ∀ i, margin s i = d i := by
  classical
  let e : Fin N ≃ Σ i, Fin (d i) := Fintype.equivOfCardEq (by simpa using h.symm)
  refine ⟨fun x => (e x).1, fun u => ?_⟩
  rw [margin_eq, Equiv.sum_comp e (fun z => if z.1 = u then (1 : ℕ) else 0)]
  rw [Fintype.sum_sigma]
  apply (Finset.sum_eq_single u ?_ ?_).trans
  · simp
  · intro j _ hj; simp [hj]
  · simp

private theorem fill (rows : Fin a → ℕ) (cols : Fin b → ℕ)
    (h : ∑ u, rows u = ∑ v, cols v) :
    ∃ C : Fin a → Fin b → ℕ, (∀ u, ∑ v, C u v = rows u) ∧
      (∀ v, ∑ u, C u v = cols v) := by
  obtain ⟨s, hs⟩ := labels rows rfl
  obtain ⟨t, ht⟩ := labels cols h.symm
  let p := Equiv.refl (Fin (∑ u, rows u))
  have hc := counts_feasible s t p
  exact ⟨counts s t p, fun u => (hc.1 u).trans (hs u), fun v => (hc.2 v).trans (ht v)⟩

private theorem rounding (s : Fin n → Fin a) (t : Fin n → Fin b)
    (F : Fin a → Fin b → ℝ) (hf : fractional s t F) :
    ∃ T, feasible s t T ∧ ∑ u, ∑ v, |(T u v : ℝ) - F u v| ≤ 2 * a * b := by
  let L (u v) := ⌊F u v⌋₊
  have below u v : (L u v : ℝ) ≤ F u v := Nat.floor_le (hf.1 u v)
  have rows u : ∑ v, L u v ≤ margin s u := by
    exact_mod_cast ((Finset.sum_le_sum fun v _ => below u v).trans_eq (hf.2.1 u))
  have cols v : ∑ u, L u v ≤ margin t v := by
    exact_mod_cast ((Finset.sum_le_sum fun u _ => below u v).trans_eq (hf.2.2 v))
  let du u := margin s u - ∑ v, L u v
  let dv v := margin t v - ∑ u, L u v
  have hu u : du u + ∑ v, L u v = margin s u := Nat.sub_add_cancel (rows u)
  have hv v : dv v + ∑ u, L u v = margin t v := Nat.sub_add_cancel (cols v)
  have equal : ∑ u, du u = ∑ v, dv v := by
    have total {m : ℕ} (tag : Fin n → Fin m) : ∑ i, margin tag i = n := by
      simp_rw [margin_eq]
      rw [Finset.sum_comm]
      simp
    have ru := Finset.sum_congr (s₁ := Finset.univ) rfl (fun u _ => hu u)
    have cv := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ => hv v)
    simp only [Finset.sum_add_distrib, total] at ru cv
    rw [Finset.sum_comm (f := L)] at ru
    omega
  obtain ⟨C, hC, hC'⟩ := fill du dv equal
  let T u v := C u v + L u v
  have mass u : ∑ v, (C u v : ℝ) = ∑ v, (F u v - L u v) := by
    have aux : ∑ v, C u v + ∑ v, L u v = margin s u := (hC u) ▸ hu u
    have aux' : (∑ v, (C u v : ℝ)) + ∑ v, (L u v : ℝ) = margin s u := by exact_mod_cast aux
    rw [Finset.sum_sub_distrib, hf.2.1]
    linarith
  refine ⟨T, ⟨fun u => by simpa [T, Finset.sum_add_distrib, hC] using hu u,
    fun v => by simpa [T, Finset.sum_add_distrib, hC'] using hv v⟩, ?_⟩
  calc
    _ ≤ ∑ u, ∑ v, ((C u v : ℝ) + (F u v - L u v)) := by
      apply Finset.sum_le_sum
      intro u _
      apply Finset.sum_le_sum
      intro v _
      have diff : (T u v : ℝ) - F u v = (C u v : ℝ) - (F u v - L u v) := by
        simp [T]
        ring
      rw [diff]
      have triangle := abs_sub_le (C u v : ℝ) 0 (F u v - L u v)
      rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg (show 0 ≤ (C u v : ℝ) by positivity),
        abs_of_nonneg (sub_nonneg.mpr (below u v))] at triangle
      exact triangle
    _ = ∑ u, ∑ v, (2 * (F u v - L u v)) := by
      simp_rw [Finset.sum_add_distrib, mass, ← Finset.mul_sum, two_mul]
    _ ≤ ∑ _u : Fin a, ∑ _v : Fin b, (2 : ℝ) := by
      exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => by
        have := Nat.lt_floor_add_one (F u v)
        dsimp [L]
        linarith
    _ = 2 * a * b := by simp; ring

theorem result : type_of% @OMA.S_mo_419714.main := by
  intro n a b k Y Z Ω s t U V eY eZ BY BZ hY hZ hU hW r
  let δ := (n : ℝ) * (eY * BZ + BY * eZ)
  have approx (p : Equiv.Perm (Fin n)) (i j : Fin k) :
      |cross Y Z p i j - ∑ x, U (s x) i * V (t (p x)) j| ≤ δ := by
    unfold cross
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _x : Fin n, (eY * BZ + BY * eZ) := by
        apply Finset.sum_le_sum
        intro x _
        have decomp : Y x i * Z (p x) j - U (s x) i * V (t (p x)) j =
            (Y x i - U (s x) i) * Z (p x) j + U (s x) i * (Z (p x) j - V (t (p x)) j) := by ring
        rw [decomp]
        apply (abs_add_le _ _).trans
        simp only [abs_mul]
        exact add_le_add (mul_le_mul (hY x i) (hW (p x) j) (abs_nonneg _)
          ((abs_nonneg _).trans (hY x i))) (mul_le_mul (hU (s x) i) (hZ (p x) j)
          (abs_nonneg _) ((abs_nonneg _).trans (hU (s x) i)))
      _ = δ := by simp [δ, mul_add]
  have transfer {x y z : ℝ} (h : |x - y| ≤ δ) (hy : |y - z| ≤ r) : |x - z| ≤ r + δ := by
    linarith [abs_sub_le x y z]
  have lift (T : Fin a → Fin b → ℕ) (hT : feasible s t T) (q : ℝ)
      (hfit : fits (compressed U V T) Ω q) : ∃ p, fits (cross Y Z p) Ω (q + δ) := by
    obtain ⟨p, hp⟩ := realize s t T hT
    refine ⟨p, fun i j => ?_⟩
    have h1 := approx p i j
    rw [hp (fun u v => U u i * V v j)] at h1
    have h2 := abs_sub_le (cross Y Z p i j) (compressed U V T i j) (Ω i j)
    have h3 := hfit i j
    unfold compressed at h2 h3
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨p, hp⟩
    refine ⟨counts s t p, counts_feasible s t p, fun i j => ?_⟩
    unfold compressed
    rw [counts_total s t p (fun u v => U u i * V v j)]
    apply transfer _ (hp i j)
    simpa only [abs_sub_comm] using approx p i j
  · rintro ⟨T, hT, hfit⟩
    exact lift T hT r hfit
  · intro F W hF hW0 hweight hfit
    obtain ⟨T, hT, herr⟩ := rounding s t F hF
    have near (i j : Fin k) :
        |compressed U V T i j - ∑ u, ∑ v, F u v * (U u i * V v j)| ≤ 2 * a * b * W := by
      unfold compressed
      simp_rw [← Finset.sum_sub_distrib, ← sub_mul]
      calc
        _ ≤ ∑ u, ∑ v, |((T u v : ℝ) - F u v) * (U u i * V v j)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ =>
            Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ u, ∑ v, |(T u v : ℝ) - F u v| * W := by
          exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hweight u v i j) (abs_nonneg _)
        _ ≤ _ := by simpa only [Finset.sum_mul] using mul_le_mul_of_nonneg_right herr hW0
    have good : fits (compressed U V T) Ω (r + 2 * a * b * W) := by
      intro i j
      have hh := abs_sub_le (compressed U V T i j) (∑ u, ∑ v, F u v * (U u i * V v j)) (Ω i j)
      have hh' := hfit i j
      dsimp at hh'
      linarith [near i j]
    obtain ⟨p, hp⟩ := lift T hT _ good
    exact ⟨p, fun i j => by linarith [hp i j]⟩

end RowMatching

theorem OMA.solution : type_of% @OMA.S_mo_419714.main := RowMatching.result
