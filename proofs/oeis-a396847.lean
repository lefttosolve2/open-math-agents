import OMAStatements.S_oeis_a396847

/-!
The increasing polynomial iterates stabilize coefficient by coefficient. At a
nonnegative input their boundedness is equivalent to convergence of the resulting
series. The bounded-b d consists of the inputs whose iterates stay at most
S, so its supremum belongs to it. If the limit there were below S, a geometric
tail estimate would give a O input with a bounded b.
-/

namespace OMA.A396847
open OMA.S_oeis_a396847 Polynomial Finset Filter
open scoped Topology

noncomputable def c (n : ℕ) (x : ℝ) := (F n).eval₂ (Nat.castRingHom ℝ) x

theorem G (x : ℝ) : c 0 x = x + x^2 := by simp [c, F]

theorem z (n : ℕ) (x : ℝ) :
    c (n+1) x = c n x + (c n x)^(Nat.nth Nat.Prime (n+1)) := by
  simp [c, F, eval₂_add, eval₂_pow]

theorem Q (n : ℕ) : Continuous (c n) := by
  induction n with
  | zero =>
    change Continuous (fun x : ℝ => c 0 x)
    simp only [G]
    fun_prop
  | succ n ih =>
    change Continuous (fun x : ℝ => c (n+1) x)
    simp only [z]
    exact ih.add (ih.pow _)

private theorem T (n : ℕ) : (X : ℕ[X]) ∣ F n := by
  induction n with
  | zero => exact dvd_add (dvd_refl _) (dvd_pow_self _ (by decide : 2 ≠ 0))
  | succ n ih =>
    exact dvd_add ih (ih.trans (dvd_pow_self _ (Nat.prime_nth_prime _).ne_zero))

private theorem I (k : ℕ) : Monotone (fun n => (F n).coeff k) := by
  apply monotone_nat_of_le_succ
  intro n
  simp [F, coeff_add]

theorem A {k n : ℕ} (hkn : k ≤ n) : (F n).coeff k = a k := by
  induction n, hkn using Nat.le_induction with
  | base => rfl
  | succ n hkn ih =>
    have hp := Nat.add_two_le_nth_prime (n+1)
    have hX := X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (T n) (Nat.nth Nat.Prime (n+1)))
    rw [F, coeff_add, hX k (by omega), add_zero, ih]

private theorem J (n k : ℕ) : (F n).coeff k ≤ a k := by
  rcases le_total n k with h|h
  · exact I k h
  · exact (A h).le

private theorem o (N : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ k ∈ range N, (a k : ℝ)*x^k ≤ c N x := by
  let M := max N ((F N).natDegree + 1)
  rw [c, eval₂_eq_sum_range' _ (show (F N).natDegree < M by dsimp [M]; omega)]
  calc
    _ = ∑ k ∈ range N, (((F N).coeff k : ℕ) : ℝ)*x^k := by
      apply sum_congr rfl
      intro k hk
      rw [A (mem_range.mp hk).le]
    _ ≤ ∑ k ∈ range M, (((F N).coeff k : ℕ) : ℝ)*x^k := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono (le_max_left _ _))
      intros
      positivity

private theorem E (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    c n x ≤ ∑ k ∈ range ((F n).natDegree+1), (a k : ℝ)*x^k := by
  rw [c, eval₂_eq_sum_range]
  apply sum_le_sum
  intro k _
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (J n k)) (pow_nonneg hx k)

theorem K {x t : ℝ} (hx : 0 ≤ x) :
    HasSum (fun n => (a n : ℝ)*x^n) t ↔ Tendsto (fun n => c n x) atTop (𝓝 t) := by
  have P (n : ℕ) : 0 ≤ (a n : ℝ)*x^n := by positivity
  have forward {v : ℝ} (hs : HasSum (fun n => (a n : ℝ)*x^n) v) :
      Tendsto (fun n => c n x) atTop (𝓝 v) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (hs.tendsto_sum_nat) tendsto_const_nhds
    · exact fun n => o n hx
    · intro n
      exact (E n hx).trans (sum_le_hasSum _ (fun i _ => P i) hs)
  refine ⟨forward, fun hv => ?_⟩
  have Y : Monotone (fun n => c n x) := by
    apply monotone_nat_of_le_succ
    intro n
    have nn : 0 ≤ c n x := by
      rw [c, eval₂_eq_sum_range]
      exact sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx _)
    rw [z]
    exact le_add_of_nonneg_right (pow_nonneg nn _)
  have j (n : ℕ) : c n x ≤ t :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hv ((eventually_ge_atTop n).mono fun m hm => Y hm)
  obtain ⟨v, hs⟩ := summable_of_sum_range_le P (fun n => (o n hx).trans (j n))
  exact tendsto_nhds_unique (forward hs) hv ▸ hs

end OMA.A396847

namespace OMA.A396847
open Set Filter Topology

def b (e : ℕ → ℕ) : ℕ → ℝ → ℝ
  | 0, x => x
  | n+1, x => b e n x + (b e n x)^(e n)

theorem a0 (e : ℕ → ℕ) (x : ℝ) : b e 0 x = x := rfl

theorem a1 (e : ℕ → ℕ) (n : ℕ) (x : ℝ) :
    b e (n+1) x = b e n x + (b e n x)^(e n) := rfl

theorem q {e : ℕ → ℕ} {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ b e n x := by
  induction n with
  | zero => exact hx
  | succ n ih => exact add_nonneg ih (pow_nonneg ih _)

theorem g {e : ℕ → ℕ} {x : ℝ} (hx : 0 ≤ x) :
    Monotone (fun n => b e n x) := by
  apply monotone_nat_of_le_succ
  intro n
  exact le_add_of_nonneg_right (pow_nonneg (q hx n) _)

theorem u {e : ℕ → ℕ} {x : ℝ} (hx : 0 ≤ x) :
    BddAbove (range (fun n => b e n x)) ↔ ∀ n, b e n x ≤ 1 := by
  refine ⟨?_,fun h => ⟨1, by simpa [upperBounds] using h⟩⟩
  rintro ⟨M,hM⟩ n
  by_contra! hn
  have grow (k : ℕ) : b e n x + k ≤ b e (n+k) x := by
    induction k with
    | zero => simp
    | succ k ih =>
      have S : 1 ≤ b e (n+k) x :=
        hn.le.trans (g hx (Nat.le_add_right n k))
      have a7 : 1 ≤ b e (n+k) x ^ (e (n+k)) := one_le_pow₀ S
      rw [Nat.cast_succ]
      change b e n x + ((k:ℝ)+1) ≤ b e (n+k) x + b e (n+k) x ^ e (n+k)
      linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (M - b e n x)
  have hb : b e (n+k) x ≤ M := hM (Set.mem_range_self _)
  linarith [grow k]

def d (e : ℕ → ℕ) : Set ℝ := {x | 0 ≤ x ∧ ∀ n, b e n x ≤ 1}

theorem p (e : ℕ → ℕ) (n : ℕ) : Continuous (b e n) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih => exact ih.add (ih.pow _)

private theorem w (e : ℕ → ℕ) : BddAbove (d e) :=
  ⟨1,fun _ hx => hx.2 0⟩

theorem C (e : ℕ → ℕ) (he : ∀ n, n+1 ≤ e n) : sSup (d e) ∈ d e := by
  have W : IsClosed (d e) := by
    have a3 : d e = Ici 0 ∩ ⋂ n, {x : ℝ | b e n x ≤ 1} := by
      ext x
      simp [d]
    rw [a3]
    exact isClosed_Ici.inter (isClosed_iInter fun n => isClosed_le (p e n) continuous_const)
  have zero (n) : b e n 0 = 0 := by
    induction n with
    | zero => rfl
    | succ n h => simp [b,h,zero_pow (by have := he n; omega : e n ≠ 0)]
  exact W.csSup_mem ⟨0,le_rfl,fun n => by simp [zero]⟩ (w e)

private theorem a4 {e : ℕ → ℕ} (he : ∀ n, n+1 ≤ e n) {B x : ℝ}
    (hx : 0 ≤ x) (hB : 0 ≤ B) (h1 : B < 1) {N : ℕ}
    (hN : b e N x + B^(N+1)/(1-B) ≤ B) :
    x ∈ d e := by
  have P : 0 < 1-B := by linarith
  have tail (k) : b e (N+k) x + B^(N+k+1)/(1-B) ≤ B := by
    induction k with
    | zero => simpa using hN
    | succ k ih =>
      have j : b e (N+k) x ≤ B := by
        have b2 := div_nonneg (pow_nonneg hB (N+k+1)) P.le
        linarith
      have a7 : (b e (N+k) x)^(e (N+k)) ≤ B^(N+k+1) :=
        (pow_le_pow_left₀ (q hx _) j _).trans
          (pow_le_pow_of_le_one hB h1.le (he (N+k)))
      have b3 : B^(N+k+1) + B^(N+k+1+1)/(1-B) = B^(N+k+1)/(1-B) := by
        rw [pow_succ B (N+k+1)]
        field_simp
        ring
      change b e (N+k) x + (b e (N+k) x)^(e (N+k)) + B^(N+k+1+1)/(1-B) ≤ B
      linarith
  refine ⟨hx,fun n => ?_⟩
  have j (k) : b e (N+k) x ≤ 1 := by
    have := div_nonneg (pow_nonneg hB (N+k+1)) P.le
    linarith [tail k]
  rcases le_total n N with h | h
  · exact (g hx h).trans (by simpa using j 0)
  · simpa [Nat.add_sub_of_le h] using j (n-N)

/-- At the largest nonnegative initial condition with a bounded b,
the iterates increase to S. -/
theorem R (e : ℕ → ℕ) (he : ∀ n, n+1 ≤ e n) :
    Tendsto (fun n => b e n (sSup (d e))) atTop (𝓝 1) := by
  let r := sSup (d e)
  have V : r ∈ d e := C e he
  have j := (u (e := e) V.1).mpr V.2
  let M := ⨆ n, b e n r
  have hM : M ≤ 1 := ciSup_le V.2
  have upper (n : ℕ) : b e n r ≤ M := le_ciSup j n
  have a8 : Tendsto (fun n => b e n r) atTop (𝓝 M) :=
    tendsto_atTop_ciSup (g V.1) j
  suffices M = 1 by simpa only [this] using a8
  by_contra neq
  have lt : M < 1 := lt_of_le_of_ne hM neq
  let B := (M+1)/2
  have a5 : 0 ≤ M := (q (e := e) V.1 0).trans (upper 0)
  have mB : M < B := by dsimp [B]; linarith
  have B1 : B < 1 := by dsimp [B]; linarith
  have B0 : 0 ≤ B := a5.trans mB.le
  have gp := tendsto_pow_atTop_nhds_zero_of_lt_one B0 B1
  have U : 0 < (B-M)*(1-B) := mul_pos (sub_pos.mpr mB) (sub_pos.mpr B1)
  obtain ⟨k,hk⟩ := (gp.eventually_lt_const U).exists
  have hd : B^(k+1)/(1-B) < B-M :=
    (div_lt_iff₀ (sub_pos.mpr B1)).mpr ((pow_le_pow_of_le_one B0 B1.le (Nat.le_succ k)).trans_lt hk)
  have op : IsOpen {x : ℝ | b e k x < B - B^(k+1)/(1-B)} :=
    isOpen_lt (p e k) continuous_const
  have a9 : r ∈ {x : ℝ | b e k x < B - B^(k+1)/(1-B)} := by
    change b e k r < _
    linarith [upper k]
  obtain ⟨δ,hδ,ball⟩ := Metric.isOpen_iff.mp op r a9
  have a6 : r+δ/2 ∈ Metric.ball r δ := by
    rw [Metric.mem_ball,Real.dist_eq]
    have : r+δ/2-r = δ/2 := by ring
    rw [this,abs_of_pos (by linarith)]
    linarith
  have b0 := ball a6
  change b e k (r+δ/2) < _ at b0
  have O := a4 he (x := r+δ/2) (by linarith [V.1]) B0 B1 (N := k) (by linarith)
  have b1 : r+δ/2 ≤ r := le_csSup (w e) O
  linarith

end OMA.A396847

namespace OMA.A396847
open Filter Set Topology S_oeis_a396847

private theorem D (n : ℕ) : n+1 ≤ Nat.nth Nat.Prime n := by
  exact (Nat.le_succ _).trans (Nat.add_two_le_nth_prime n)

private theorem L (n : ℕ) (x : ℝ) :
    c n x = b (Nat.nth Nat.Prime) (n+1) x := by
  induction n with
  | zero => simp [G, b, Nat.nth_prime_zero_eq_two]
  | succ n ih => rw [z, ih]; rfl

private theorem s {x t : ℝ} (hx : 0 ≤ x) :
    HasSum (fun n => (a n : ℝ)*x^n) t ↔
      Tendsto (fun n => b (Nat.nth Nat.Prime) n x) atTop (𝓝 t) := by
  rw [K hx]
  simpa only [L] using (tendsto_add_atTop_iff_nat
    (f := fun n => b (Nat.nth Nat.Prime) n x) (l := 𝓝 t) 1)

private theorem H : r = sSup (d (Nat.nth Nat.Prime)) := by
  unfold r
  congr 1
  ext x
  change (0 ≤ x ∧ Summable (fun n => (a n : ℝ)*x^n)) ↔
    0 ≤ x ∧ ∀ n, b (Nat.nth Nat.Prime) n x ≤ 1
  refine and_congr_right fun hx => ?_
  constructor
  · intro hs
    exact (u hx).mp ((s hx).mp hs.hasSum).isBoundedUnder_le.bddAbove_range
  · intro h
    have hb := (u hx).mpr h
    exact ((s hx).mpr (tendsto_atTop_ciSup (g hx) hb)).summable

theorem a2 : HasSum (fun n => (a n : ℝ)*r^n) 1 ∧ Tendsto y atTop (𝓝 1) := by
  have ha := R (Nat.nth Nat.Prime) D
  rw [← H] at ha
  have Z := C (Nat.nth Nat.Prime) D
  rw [← H] at Z
  refine ⟨(s Z.1).mpr ha, ?_⟩
  have eq (n : ℕ) : y n = b (Nat.nth Nat.Prime) n r := by
    induction n with
    | zero => rfl
    | succ n ih => rw [y, ih]; rfl
  rw [show y = (fun n => b (Nat.nth Nat.Prime) n r) from funext eq]
  exact ha

end OMA.A396847

theorem OMA.solution : type_of% @OMA.S_oeis_a396847.main := OMA.A396847.hanna
