import OMAStatements.S_mo_342881

/-!
# Highest-order estimate and derivative transfer for Type II spline error

Source: Hall and Meyer's conjecture, https://mathoverflow.net/questions/342881.
Credit: @treybeathard-jpg.

The top-order bound follows from two independent inputs. H1 compares the
interpolant's m-th derivative with any competing order-m spline obeying the
relevant endpoint conditions. H2 constructs such a competitor with uniform
error of order h^m.

For the lower derivatives, knot interpolation starts the zero-density
estimate. Rolle's theorem and the vanishing even endpoint jets show that
the r-th error has a zero within 3^r mesh widths of any point. A mean value
estimate then transfers a bound for the next derivative. The linear case
m = 1 is proved on each closed mesh interval.
-/

namespace OMA.R_mo_342881_R1

open OMA.S_mo_342881 Set

private theorem mo342881_piece_deriv (m n : ℕ) (hn : 0 < n)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ (2 * m) f (interval x)) (p : Fin n → Polynomial ℝ) :
    ∀ k < 2 * m, ∀ (i : Fin n) (t : ℝ), t ∈ Icc (x i.castSucc) (x i.succ) →
      HasDerivWithinAt (fun z => iteratedDerivWithin k f (interval x) z - polyJet k (p i) z)
        (iteratedDerivWithin (k + 1) f (interval x) t - polyJet (k + 1) (p i) t)
        (Icc (x i.castSucc) (x i.succ)) t := by
  intro k hk i t ht
  have hab : x 0 < x (Fin.last n) := hx (show (0 : Fin (n + 1)) < Fin.last n from hn)
  have hsub : Icc (x i.castSucc) (x i.succ) ⊆ interval x :=
    Icc_subset_Icc (hx.monotone (Fin.zero_le _)) (hx.monotone (Fin.le_last _))
  have hf' : HasDerivWithinAt (iteratedDerivWithin k f (interval x))
      (iteratedDerivWithin (k + 1) f (interval x) t) (interval x) t := by
    rw [iteratedDerivWithin_succ]
    exact (hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast hk)
      (uniqueDiffOn_Icc hab) t (hsub ht)).hasDerivWithinAt
  have hp : HasDerivWithinAt (fun z => polyJet k (p i) z) (polyJet (k + 1) (p i) t)
      (Icc (x i.castSucc) (x i.succ)) t := by
    simpa only [polyJet, Function.iterate_succ_apply'] using
      (((Polynomial.derivative : Polynomial ℝ → Polynomial ℝ)^[k]) (p i)).hasDerivWithinAt t
        (Icc (x i.castSucc) (x i.succ))
  exact (hf'.mono hsub).sub hp

/-- Closed pieces agree on overlaps for every jet order required to match at knots. -/
private theorem typeII_polyJet_eqOn_overlap {m n : ℕ} {x : Fin (n + 1) → ℝ}
    {f : ℝ → ℝ} {p : Fin n → Polynomial ℝ}
    (hx : StrictMono x) (hp : IsTypeIIInterpolant m x f p)
    {k : ℕ} (hk : k ≤ 2 * m - 2)
    {i j : Fin n} {t : ℝ}
    (hi : t ∈ Set.Icc (x i.castSucc) (x i.succ))
    (hj : t ∈ Set.Icc (x j.castSucc) (x j.succ)) :
    polyJet k (p i) t = polyJet k (p j) t := by
  wlog hij : i ≤ j generalizing i j
  · exact (this hj hi (le_of_not_ge hij)).symm
  rcases eq_or_lt_of_le hij with rfl | hij
  · rfl
  have hindex : i.succ ≤ j.castSucc := by
    change i.val + 1 ≤ j.val
    exact Nat.succ_le_of_lt hij
  have hback : j.castSucc ≤ i.succ :=
    hx.le_iff_le.mp (hj.1.trans hi.2)
  have hsame := le_antisymm hindex hback
  have hval : i.val + 1 = j.val := congrArg Fin.val hsame
  have ht : t = x i.succ :=
    le_antisymm hi.2 (le_trans (hx.monotone hindex) hj.1)
  rw [ht]
  exact hp.2.2.1 i j hval k hk

/-- In the range m ≥ 2, matching covers all jets through order m. -/
private theorem typeII_polyJet_eqOn_overlap_of_le_m {m n : ℕ} {x : Fin (n + 1) → ℝ}
    {f : ℝ → ℝ} {p : Fin n → Polynomial ℝ}
    (hm : 2 ≤ m) (hx : StrictMono x) (hp : IsTypeIIInterpolant m x f p)
    {k : ℕ} (hk : k ≤ m)
    {i j : Fin n} {t : ℝ}
    (hi : t ∈ Set.Icc (x i.castSucc) (x i.succ))
    (hj : t ∈ Set.Icc (x j.castSucc) (x j.succ)) :
    polyJet k (p i) t = polyJet k (p j) t :=
  typeII_polyJet_eqOn_overlap hx hp (by omega) hi hj

private theorem spline_mesh_cover {n : ℕ} (hn : 0 < n) (x : Fin (n+1) → ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc (x 0) (x (Fin.last n))) :
    ∃ i : Fin n, t ∈ Set.Icc (x i.castSucc) (x i.succ) := by
  by_contra none
  have hnext (i : Fin n) (hi : x i.castSucc ≤ t) : x i.succ < t :=
    lt_of_not_ge fun h => none ⟨i, hi, h⟩
  have hleft : ∀ (k : ℕ) (hk : k < n+1), x ⟨k,hk⟩ ≤ t := by
    intro k
    induction k with
    | zero => exact fun _ => ht.1
    | succ k ih =>
      intro hk
      exact (hnext ⟨k, by omega⟩ (ih (by omega))).le
  have last : (⟨n-1, by omega⟩ : Fin n).succ = Fin.last n :=
    Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega)
  have h := hnext ⟨n-1, by omega⟩ (hleft (n-1) (by omega))
  rw [last] at h
  exact (not_lt.mpr ht.2) h

private theorem spline_mesh_zeros {n : ℕ} (hn : 0 < n) (x : Fin (n+1) → ℝ)
    {h : ℝ} (hg : ∀ i : Fin n, x i.succ - x i.castSucc ≤ h)
    (F : ℝ → ℝ) (hz : ∀ i : Fin (n+1), F (x i) = 0)
    (t : ℝ) (ht : t ∈ Set.Icc (x 0) (x (Fin.last n)))
    (hx : StrictMono x) :
    ∃ y ∈ Set.Icc (x 0) (x (Fin.last n)), F y = 0 ∧ |t-y| ≤ h := by
  obtain ⟨i, hl, hu⟩ := spline_mesh_cover hn x ht
  refine ⟨x i.castSucc, ⟨hx.monotone (Fin.zero_le _), hx.monotone (Fin.le_last _)⟩, hz _, ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  exact by linarith [hg i]

private theorem spline_mesh_deriv {n : ℕ} (hn : 0 < n) (x : Fin (n+1) → ℝ)
    {F : ℝ → ℝ} {z d : ℝ}
    (hp : ∀ i : Fin n, z ∈ Set.Icc (x i.castSucc) (x i.succ) →
      HasDerivWithinAt F d (Set.Icc (x i.castSucc) (x i.succ)) z) :
    HasDerivWithinAt F d (Set.Icc (x 0) (x (Fin.last n))) z := by
  have outside (s : Set ℝ) (hs : IsClosed s) (hz : z ∉ s) :
      HasDerivWithinAt F d s z := by
    rw [hasDerivWithinAt_iff_tendsto_slope' hz,
      notMem_closure_iff_nhdsWithin_eq_bot.mp (by rwa [hs.closure_eq])]
    exact Filter.tendsto_bot
  let I (i : Fin n) := Set.Icc (x i.castSucc) (x i.succ)
  have hpiece (i : Fin n) : HasDerivWithinAt F d (I i) z := by
    by_cases h : z ∈ I i
    · exact hp i h
    · exact outside _ isClosed_Icc h
  have hfin (s : Finset (Fin n)) : HasDerivWithinAt F d (⋃ i ∈ (s : Set (Fin n)), I i) z := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.coe_empty, Set.biUnion_empty]
      exact outside _ isClosed_empty (Set.notMem_empty _)
    | @insert i s _ ih =>
      rw [Finset.coe_insert, Set.biUnion_insert]
      exact (hpiece i).union ih
  apply (hfin Finset.univ).mono
  intro t ht
  obtain ⟨i, hi⟩ := spline_mesh_cover hn x ht
  exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ _, hi⟩

private theorem spline_glue_jets {m n : ℕ} (hn : 0 < n) (x : Fin (n+1) → ℝ)
    (J : ℕ → Fin n → ℝ → ℝ)
    (hglue : ∀ k ≤ m, ∀ i j : Fin n, ∀ t ∈ Set.Icc (x i.castSucc) (x i.succ),
      t ∈ Set.Icc (x j.castSucc) (x j.succ) → J k i t = J k j t)
    (hd : ∀ k < m, ∀ i : Fin n, ∀ t ∈ Set.Icc (x i.castSucc) (x i.succ),
      HasDerivWithinAt (J k i) (J (k+1) i t) (Set.Icc (x i.castSucc) (x i.succ)) t) :
    ∃ E : ℕ → ℝ → ℝ,
      (∀ k ≤ m, ∀ i : Fin n, ∀ t ∈ Set.Icc (x i.castSucc) (x i.succ), E k t = J k i t) ∧
      (∀ k < m, ContinuousOn (E k) (Set.Icc (x 0) (x (Fin.last n)))) ∧
      (∀ k < m, ∀ t ∈ Set.Ioo (x 0) (x (Fin.last n)), HasDerivAt (E k) (E (k+1) t) t) := by
  classical
  let E (k : ℕ) (t : ℝ) := if h : ∃ i : Fin n, t ∈ Set.Icc (x i.castSucc) (x i.succ)
    then J k h.choose t else 0
  have eqn (k : ℕ) (hk : k ≤ m) (i : Fin n) (t : ℝ)
      (ht : t ∈ Set.Icc (x i.castSucc) (x i.succ)) : E k t = J k i t := by
    have h : ∃ j : Fin n, t ∈ Set.Icc (x j.castSucc) (x j.succ) := ⟨i,ht⟩
    dsimp only [E]
    rw [dif_pos h]
    exact hglue k hk _ _ t h.choose_spec ht
  have der (k : ℕ) (hk : k < m) (t : ℝ) :
      HasDerivWithinAt (E k) (E (k+1) t) (Set.Icc (x 0) (x (Fin.last n))) t := by
    apply spline_mesh_deriv hn x
    intro i hi
    rw [eqn (k+1) hk i t hi]
    exact (hd k hk i t hi).congr_of_mem (eqn k hk.le i) hi
  exact ⟨E, eqn, fun k hk t _ => (der k hk t).continuousWithinAt,
    fun k hk t ht => (der k hk t).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩

private theorem spline_error_jets (m : ℕ) (hm : 2 ≤ m)
    (n : ℕ) (hn : 0 < n) (x : Fin (n+1) → ℝ) (hx : StrictMono x)
    (f : ℝ → ℝ) (hf : ContDiffOn ℝ (2*m) f (interval x))
    (p : Fin n → Polynomial ℝ) (hp : IsTypeIIInterpolant m x f p) :
    ∃ E : ℕ → ℝ → ℝ,
      (∀ k ≤ m, ∀ i : Fin n, ∀ t ∈ Set.Icc (x i.castSucc) (x i.succ),
        E k t = iteratedDerivWithin k f (interval x) t - polyJet k (p i) t) ∧
      (∀ k < m, ContinuousOn (E k) (interval x)) ∧
      (∀ k < m, ∀ t ∈ Set.Ioo (x 0) (x (Fin.last n)), HasDerivAt (E k) (E (k+1) t) t) := by
  apply spline_glue_jets (m := m) hn x
    (fun k i t => iteratedDerivWithin k f (interval x) t - polyJet k (p i) t)
  · intro k hk i j t hi hj
    exact congrArg (fun y => iteratedDerivWithin k f (interval x) t - y)
      (typeII_polyJet_eqOn_overlap_of_le_m hm hx hp hk hi hj)
  · intro k hk
    exact mo342881_piece_deriv m n hn x hx f hf p k (by omega)
/-- A zero within distance `h` of every point of a closed interval gives the analogous
bound `3^r * h` for the rth jet, when the even jets vanish at both endpoints. -/
private theorem mo342881_rolle_cover (F : ℕ → ℝ → ℝ) (a b h : ℝ) (r : ℕ)
    (hab : a < b) (hh : 0 < h)
    (hc : ∀ k ≤ r, ContinuousOn (F k) (Icc a b))
    (hd : ∀ k < r, ∀ x ∈ Ioo a b, HasDerivAt (F k) (F (k + 1) x) x)
    (he : ∀ k ≤ r, Even k → F k a = 0 ∧ F k b = 0)
    (hzero : ∀ t ∈ Icc a b, ∃ z ∈ Icc a b, F 0 z = 0 ∧ |z - t| ≤ h) :
    ∀ t ∈ Icc a b, ∃ z ∈ Icc a b, F r z = 0 ∧ |z - t| ≤ (3 : ℝ)^r * h := by
  have cover : ∀ k ≤ r, ∀ t ∈ Icc a b,
      ∃ z ∈ Icc a b, F k z = 0 ∧ |z - t| ≤ (3 : ℝ)^k * h := by
    intro k
    induction k with
    | zero => simpa using fun (_ : 0 ≤ r) => hzero
    | succ k ih =>
      intro hk t ht
      let D := (3 : ℝ)^k * h
      have hD : 0 < D := mul_pos (pow_pos (by norm_num) _) hh
      have hkr : k < r := by omega
      have hbound : (3 : ℝ)^(k + 1) * h = 3 * D := by
        dsimp [D]
        rw [pow_succ]
        ring
      rw [hbound]
      change a ≤ t ∧ t ≤ b at ht
      have make_zero (l u : ℝ) (hl : a ≤ l) (hu : u ≤ b) (hlu : l < u)
          (hl0 : F k l = 0) (hu0 : F k u = 0)
          (hldist : t - 3 * D ≤ l) (hudist : u ≤ t + 3 * D) :
          ∃ z ∈ Icc a b, F (k + 1) z = 0 ∧ |z - t| ≤ 3 * D := by
        obtain ⟨z, hz, hz0⟩ := exists_hasDerivAt_eq_zero hlu
          ((hc k hkr.le).mono (Icc_subset_Icc hl hu)) (hl0.trans hu0.symm)
          (fun x hx => hd k hkr x ((Ioo_subset_Ioo hl hu) hx))
        exact ⟨z, ⟨hl.trans hz.1.le, hz.2.le.trans hu⟩, hz0,
          abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩
      have left_zero (hleft : a ≤ t - 2 * D) :
          ∃ l ∈ Icc a b, F k l = 0 ∧ t - 3 * D ≤ l ∧ l < t := by
        obtain ⟨l, hl, hl0, hdist⟩ := ih hkr.le (t - 2 * D)
          ⟨hleft, by linarith [ht.2]⟩
        change |l - (t - 2 * D)| ≤ D at hdist
        exact ⟨l, hl, hl0, by linarith [(abs_le.mp hdist).1],
          by linarith [(abs_le.mp hdist).2]⟩
      have right_zero (hright : t + 2 * D ≤ b) :
          ∃ u ∈ Icc a b, F k u = 0 ∧ u ≤ t + 3 * D ∧ t < u := by
        obtain ⟨u, hu, hu0, hdist⟩ := ih hkr.le (t + 2 * D)
          ⟨by linarith [ht.1], hright⟩
        change |u - (t + 2 * D)| ≤ D at hdist
        exact ⟨u, hu, hu0, by linarith [(abs_le.mp hdist).2],
          by linarith [(abs_le.mp hdist).1]⟩
      rcases Nat.even_or_odd k with hEven | hOdd
      · obtain ⟨ha0, hb0⟩ := he k hkr.le hEven
        have hL : ∃ l ∈ Icc a b, F k l = 0 ∧ t - 3 * D ≤ l ∧
            l ≤ t ∧ (l < t ∨ l = a) := by
          by_cases hl : a ≤ t - 2 * D
          · obtain ⟨l, hlab, hl0, hld, hlt⟩ := left_zero hl
            exact ⟨l, hlab, hl0, hld, hlt.le, Or.inl hlt⟩
          · exact ⟨a, ⟨le_rfl, hab.le⟩, ha0, by linarith, ht.1, Or.inr rfl⟩
        have hU : ∃ u ∈ Icc a b, F k u = 0 ∧ u ≤ t + 3 * D ∧
            t ≤ u ∧ (t < u ∨ u = b) := by
          by_cases hu : t + 2 * D ≤ b
          · obtain ⟨u, huab, hu0, hud, htu⟩ := right_zero hu
            exact ⟨u, huab, hu0, hud, htu.le, Or.inl htu⟩
          · exact ⟨b, ⟨hab.le, le_rfl⟩, hb0, by linarith, ht.2, Or.inr rfl⟩
        obtain ⟨l, hl, hl0, hld, hlt, hlcase⟩ := hL
        obtain ⟨u, hu, hu0, hud, htu, hucase⟩ := hU
        have hlu : l < u := by
          rcases hlcase with hl' | rfl
          · exact hl'.trans_le htu
          rcases hucase with hu' | rfl
          · exact hlt.trans_lt hu'
          · exact hab
        exact make_zero l u hl.1 hu.2 hlu hl0 hu0 hld hud
      · have hNextEven : Even (k + 1) := by
          obtain ⟨j, hj⟩ := hOdd
          exact ⟨j + 1, by omega⟩
        obtain ⟨ha0, hb0⟩ := he (k + 1) hk hNextEven
        by_cases hl : a ≤ t - 2 * D
        · by_cases hu : t + 2 * D ≤ b
          · obtain ⟨l, hlab, hl0, hld, hlt⟩ := left_zero hl
            obtain ⟨u, huab, hu0, hud, htu⟩ := right_zero hu
            exact make_zero l u hlab.1 huab.2 (hlt.trans htu) hl0 hu0 hld hud
          · exact ⟨b, ⟨hab.le, le_rfl⟩, hb0, abs_le.mpr ⟨by linarith [ht.2], by linarith⟩⟩
        · exact ⟨a, ⟨le_rfl, hab.le⟩, ha0, abs_le.mpr ⟨by linarith, by linarith [ht.1]⟩⟩
  exact cover r le_rfl

/-- A derivative bound on an open interval gives the same Lipschitz bound
up to its endpoints when the function is continuous there. -/
private theorem abs_sub_le_of_deriv_bound {f : ℝ → ℝ} {a b D u v : ℝ}
    (hcont : ContinuousOn f (Icc a b)) (hdiff : DifferentiableOn ℝ f (Ioo a b))
    (hbound : ∀ w ∈ Ioo a b, |deriv f w| ≤ D)
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    |f v - f u| ≤ |v - u| * D := by
  wlog huv : u ≤ v generalizing u v
  · rw [abs_sub_comm (f v) (f u), abs_sub_comm v u]
    exact this hv hu (le_of_not_ge huv)
  rcases eq_or_lt_of_le huv with rfl | huv
  · simp
  have hc : Icc u v ⊆ Icc a b := Icc_subset_Icc hu.1 hv.2
  have hi : Ioo u v ⊆ Ioo a b := Ioo_subset_Ioo hu.1 hv.2
  obtain ⟨w, hw, hs⟩ := exists_deriv_eq_slope f huv (hcont.mono hc) (hdiff.mono hi)
  have hb := hbound w (hi hw)
  rw [hs, abs_div, abs_of_pos (sub_pos.mpr huv)] at hb
  rw [abs_of_pos (sub_pos.mpr huv), mul_comm]
  exact (div_le_iff₀ (sub_pos.mpr huv)).mp hb

/-- A nearby zero and a derivative bound control the value at a point of a
closed interval, including at either endpoint. -/
private theorem abs_le_of_near_zero {f : ℝ → ℝ} {a b D u v R : ℝ}
    (hcont : ContinuousOn f (Icc a b)) (hdiff : DifferentiableOn ℝ f (Ioo a b))
    (hbound : ∀ w ∈ Ioo a b, |deriv f w| ≤ D) (hD : 0 ≤ D)
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (hzero : f u = 0)
    (hnear : |v - u| ≤ R) :
    |f v| ≤ R * D := by
  have hb := abs_sub_le_of_deriv_bound hcont hdiff hbound hu hv
  rw [hzero, sub_zero] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right hnear hD)

private theorem abs_le_of_near_zero_within {F F' : ℝ → ℝ} {a b D u v R : ℝ}
    (hderiv : ∀ w ∈ Icc a b, HasDerivWithinAt F (F' w) (Icc a b) w)
    (hbound : ∀ w ∈ Ioo a b, |F' w| ≤ D) (hD : 0 ≤ D)
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (hzero : F u = 0)
    (hnear : |v - u| ≤ R) :
    |F v| ≤ R * D := by
  have hAt : ∀ w ∈ Ioo a b, HasDerivAt F (F' w) w := by
    intro w hw
    exact (hderiv w (mem_Icc_of_Ioo hw)).hasDerivAt (Icc_mem_nhds hw.1 hw.2)
  apply abs_le_of_near_zero
    (fun w hw => (hderiv w hw).continuousWithinAt)
    (fun w hw => (hAt w hw).differentiableAt.differentiableWithinAt) _ hD hu hv hzero hnear
  intro w hw
  rw [(hAt w hw).deriv]
  exact hbound w hw

private theorem exists_derivative_zero_of_endpoint_zeros {F F' : ℝ → ℝ} {a b : ℝ}
    (hab : a < b)
    (hderiv : ∀ w ∈ Icc a b, HasDerivWithinAt F (F' w) (Icc a b) w)
    (ha : F a = 0) (hb : F b = 0) :
    ∃ u ∈ Ioo a b, F' u = 0 := by
  have hAt : ∀ w ∈ Ioo a b, HasDerivAt F (F' w) w := by
    intro w hw
    exact (hderiv w (mem_Icc_of_Ioo hw)).hasDerivAt (Icc_mem_nhds hw.1 hw.2)
  obtain ⟨u, hu, hz⟩ := exists_deriv_eq_slope F hab
    (fun w hw => (hderiv w hw).continuousWithinAt)
    (fun w hw => (hAt w hw).differentiableAt.differentiableWithinAt)
  refine ⟨u, hu, ?_⟩
  simpa only [(hAt u hu).deriv, hb, ha, sub_self, zero_div] using hz

/-- At m = 1, the first-derivative error has constant C = 1 in the highest-order bound. -/
private theorem typeII_order_one_bound {n : ℕ} (hn : 0 < n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ (2 * (1 : ℕ)) f (interval x))
    {p : Fin n → Polynomial ℝ} (hp : IsTypeIIInterpolant 1 x f p)
    {h : ℝ} (hmesh : ∀ i : Fin n, x i.succ - x i.castSucc ≤ h)
    {B : ℝ} (hB : 0 ≤ B)
    (hBTop : ∀ t ∈ interval x, |iteratedDerivWithin 2 f (interval x) t| ≤ B)
    {i : Fin n} {t : ℝ} (ht : t ∈ Icc (x i.castSucc) (x i.succ)) :
    |iteratedDerivWithin 1 f (interval x) t - polyJet 1 (p i) t| ≤ h * B := by
  let a := x i.castSucc
  let b := x i.succ
  let E (k : ℕ) (z : ℝ) := iteratedDerivWithin k f (interval x) z - polyJet k (p i) z
  have hab : a < b := hx i.castSucc_lt_succ
  have hderiv (k : ℕ) (hk : k < 2) (z : ℝ) (hz : z ∈ Icc a b) :
      HasDerivWithinAt (E k) (E (k + 1) z) (Icc a b) z :=
    mo342881_piece_deriv 1 n hn x hx f hf p k hk i z hz
  have hstart : E 0 a = 0 := by
    simpa only [E, a, iteratedDerivWithin_zero, polyJet, Function.iterate_zero_apply, sub_eq_zero] using
      (hp.2.1 i).1.symm
  have hend : E 0 b = 0 := by
    simpa only [E, b, iteratedDerivWithin_zero, polyJet, Function.iterate_zero_apply, sub_eq_zero] using
      (hp.2.1 i).2.symm
  obtain ⟨u, hu, hzero⟩ := exists_derivative_zero_of_endpoint_zeros hab
    (hderiv 0 (by decide)) hstart hend
  have hsub : Icc a b ⊆ interval x :=
    Icc_subset_Icc (hx.monotone (Fin.zero_le _)) (hx.monotone (Fin.le_last _))
  have hpoly (w : ℝ) : polyJet 2 (p i) w = 0 := by
    have hdegree : (p i).natDegree < 2 := by have := hp.1 i; omega
    simp [polyJet, Polynomial.iterate_derivative_eq_zero hdegree]
  have hbound (w : ℝ) (hw : w ∈ Ioo a b) : |E (1 + 1) w| ≤ B := by
    change |iteratedDerivWithin 2 f (interval x) w - polyJet 2 (p i) w| ≤ B
    rw [hpoly, sub_zero]
    exact hBTop w (hsub (mem_Icc_of_Ioo hw))
  have hnear : |t - u| ≤ h := by
    have ht' : t ∈ Icc a b := ht
    have habh : b - a ≤ h := hmesh i
    exact abs_le.mpr ⟨by linarith [ht'.1, hu.2], by linarith [ht'.2, hu.1]⟩
  change |E 1 t| ≤ h * B
  exact abs_le_of_near_zero_within (hderiv 1 (by decide)) hbound hB (mem_Icc_of_Ioo hu) ht hzero hnear

/-- At order zero, each piece has its own interpolation zero at its left endpoint. -/
private theorem typeII_order_zero_transfer {m n : ℕ} (hm : 1 ≤ m) (hn : 0 < n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ (2 * m) f (interval x))
    {p : Fin n → Polynomial ℝ} (hp : IsTypeIIInterpolant m x f p)
    {h : ℝ} (hmesh : ∀ i : Fin n, x i.succ - x i.castSucc ≤ h)
    {D : ℝ} (hD : 0 ≤ D)
    (hbound : ∀ (i : Fin n) (w : ℝ), w ∈ Icc (x i.castSucc) (x i.succ) →
      |iteratedDerivWithin 1 f (interval x) w - polyJet 1 (p i) w| ≤ D)
    {i : Fin n} {t : ℝ} (ht : t ∈ Icc (x i.castSucc) (x i.succ)) :
    |iteratedDerivWithin 0 f (interval x) t - polyJet 0 (p i) t| ≤ h * D := by
  let a := x i.castSucc
  let b := x i.succ
  let E (k : ℕ) (z : ℝ) := iteratedDerivWithin k f (interval x) z - polyJet k (p i) z
  have hab : a < b := hx i.castSucc_lt_succ
  have hderiv (z : ℝ) (hz : z ∈ Icc a b) :
      HasDerivWithinAt (E 0) (E 1 z) (Icc a b) z :=
    mo342881_piece_deriv m n hn x hx f hf p 0 (by omega) i z hz
  have hstart : E 0 a = 0 := by
    simpa only [E, a, iteratedDerivWithin_zero, polyJet, Function.iterate_zero_apply, sub_eq_zero] using
      (hp.2.1 i).1.symm
  have ht' : t ∈ Icc a b := ht
  have hnear : |t - a| ≤ h := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht'.1)]
    exact (sub_le_sub_right ht'.2 a).trans (hmesh i)
  change |E 0 t| ≤ h * D
  exact abs_le_of_near_zero_within hderiv (fun w hw => hbound i w (mem_Icc_of_Ioo hw)) hD
    (left_mem_Icc.mpr hab.le) ht hstart hnear

private theorem transfer_error_bound (m : ℕ) (hm : 1 ≤ m) (r : ℕ) (hr : r < m)
    (n : ℕ) (hn : 0 < n) (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (f : ℝ → ℝ) (hf : ContDiffOn ℝ (2 * m) f (interval x))
    (p : Fin n → Polynomial ℝ) (hp : IsTypeIIInterpolant m x f p)
    (h : ℝ) (hh : 0 < h) (mesh : ∀ i : Fin n, x i.succ - x i.castSucc ≤ h)
    (D : ℝ) (hD : 0 ≤ D)
    (bound : ∀ i : Fin n, ∀ t ∈ Icc (x i.castSucc) (x i.succ),
      |iteratedDerivWithin (r + 1) f (interval x) t - polyJet (r + 1) (p i) t| ≤ D)
    (i : Fin n) (t : ℝ) (ht : t ∈ Icc (x i.castSucc) (x i.succ)) :
    |iteratedDerivWithin r f (interval x) t - polyJet r (p i) t| ≤
      (3 : ℝ) ^ r * h * D := by
  have sub : ∀ j : Fin n, Icc (x j.castSucc) (x j.succ) ⊆ interval x :=
    fun _ => Icc_subset_Icc (hx.monotone (Fin.zero_le _)) (hx.monotone (Fin.le_last _))
  by_cases hm₂ : 2 ≤ m
  · obtain ⟨E, piece, cont, jetDeriv⟩ := spline_error_jets m hm₂ n hn x hx f hf p hp
    let first : Fin n := ⟨0, hn⟩
    let last : Fin n := ⟨n - 1, by omega⟩
    have hfirst : first.castSucc = 0 := Fin.ext rfl
    have hlast : last.succ = Fin.last n := Fin.ext (by simp [last]; omega)
    have hlocal (j : Fin n) : x j.castSucc ≤ x j.succ :=
      hx.monotone j.castSucc_lt_succ.le
    have hab : x 0 < x (Fin.last n) := hx (show (0 : Fin (n + 1)) < Fin.last n from hn)
    have hend (k : ℕ) (hk : k ≤ r) (he : Even k) :
        E k (x 0) = 0 ∧ E k (x (Fin.last n)) = 0 := by
      obtain ⟨d, hd⟩ := he
      have hkd : k = 2 * d := by omega
      have hdlt : d < m := by omega
      have hleft :
          E k (x first.castSucc) = iteratedDerivWithin k f (interval x) (x first.castSucc)
            - polyJet k (p first) (x first.castSucc) :=
        piece k (by omega) first _ ⟨le_rfl, hlocal first⟩
      have hright :
          E k (x last.succ) = iteratedDerivWithin k f (interval x) (x last.succ)
            - polyJet k (p last) (x last.succ) :=
        piece k (by omega) last _ ⟨hlocal last, le_rfl⟩
      rw [hfirst] at hleft
      rw [hlast] at hright
      rw [hkd, (hp.2.2.2 first d hdlt).1 rfl, sub_self] at hleft
      rw [hkd, (hp.2.2.2 last d hdlt).2 (by dsimp [last]; omega), sub_self] at hright
      rw [← hkd] at hleft hright
      exact ⟨hleft, hright⟩
    have knotZeros : ∀ j : Fin (n + 1), E 0 (x j) = 0 := by
      intro j
      refine Fin.lastCases ?_ (fun l => ?_) j
      · exact (hend 0 (Nat.zero_le _) (by decide)).2
      · rw [piece 0 (Nat.zero_le _) l _ ⟨le_rfl, hlocal l⟩]
        simp [iteratedDerivWithin_zero, polyJet, (hp.2.1 l).1]
    have baseCover : ∀ z ∈ interval x, ∃ w ∈ interval x, E 0 w = 0 ∧ |w - z| ≤ h := by
      intro z hz
      obtain ⟨w, hw, hw0, hdist⟩ := spline_mesh_zeros hn x mesh (E 0) knotZeros z hz hx
      exact ⟨w, hw, hw0, by rwa [abs_sub_comm]⟩
    obtain ⟨z, hz, hz0, hdist⟩ := mo342881_rolle_cover E (x 0) (x (Fin.last n)) h r
      hab hh (fun k hk => cont k (hk.trans_lt hr))
      (fun k hk => jetDeriv k (hk.trans hr)) hend baseCover t (sub i ht)
    have hderBound : ∀ u ∈ Ioo (x 0) (x (Fin.last n)), |deriv (E r) u| ≤ D := by
      intro u hu
      obtain ⟨j, hj⟩ := spline_mesh_cover hn x (Ioo_subset_Icc_self hu)
      rw [(jetDeriv r hr u hu).deriv, piece (r + 1) hr j u hj]
      exact bound j u hj
    rw [← piece r hr.le i t ht]
    exact abs_le_of_near_zero (cont r hr) (fun u hu => (jetDeriv r hr u hu).differentiableAt.differentiableWithinAt)
      hderBound hD hz (sub i ht) hz0 (by rwa [abs_sub_comm])
  · have hm₁ : m = 1 := by omega
    have hr₀ : r = 0 := by omega
    subst m
    subst r
    simpa using typeII_order_zero_transfer hm hn hx hf hp mesh hD bound ht

/-- Uniform comparison with any order-m spline q having the required endpoint jets.
Here q approximates the m-th derivative, and need not come from an interpolant. -/
def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ A : ℝ, 0 < A ∧
    ∀ (n : ℕ), 0 < n → ∀ x : Fin (n+1) → ℝ, StrictMono x →
    ∀ f : ℝ → ℝ, ContDiffOn ℝ (2*m) f (interval x) →
    ∀ p : Fin n → Polynomial ℝ, IsTypeIIInterpolant m x f p →
    ∀ q : Fin n → Polynomial ℝ,
      (∀ i, (q i).natDegree ≤ m-1) ∧
      (∀ i j : Fin n, i.val+1 = j.val → ∀ k ≤ m-2,
        polyJet k (q i) (x i.succ) = polyJet k (q j) (x i.succ)) ∧
      (∀ (i : Fin n) (k : ℕ), k ≤ m-2 → Even (m+k) →
        (i.val = 0 → polyJet k (q i) (x 0) =
          iteratedDerivWithin (m+k) f (interval x) (x 0)) ∧
        (i.val+1 = n → polyJet k (q i) (x (Fin.last n)) =
          iteratedDerivWithin (m+k) f (interval x) (x (Fin.last n)))) →
    ∀ D : ℝ, 0 ≤ D →
      (∀ (i : Fin n) (t : ℝ), t ∈ Set.Icc (x i.castSucc) (x i.succ) →
        |iteratedDerivWithin m f (interval x) t - (q i).eval t| ≤ D) →
      ∀ (i : Fin n) (t : ℝ), t ∈ Set.Icc (x i.castSucc) (x i.succ) →
        |iteratedDerivWithin m f (interval x) t - polyJet m (p i) t| ≤ A * D

/-- Existence of an order-m spline approximation of the m-th derivative respecting the
endpoint data of the same parity as m. No interpolant appears in this assertion. -/
def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ K : ℝ, 0 < K ∧
    ∀ (n : ℕ), 0 < n → ∀ x : Fin (n+1) → ℝ, StrictMono x →
    ∀ f : ℝ → ℝ, ContDiffOn ℝ (2*m) f (interval x) →
    ∀ h : ℝ, 0 < h → (∀ i : Fin n, x i.succ - x i.castSucc ≤ h) →
    ∀ B : ℝ, 0 ≤ B →
      (∀ t ∈ interval x, |iteratedDerivWithin (2*m) f (interval x) t| ≤ B) →
    ∃ q : Fin n → Polynomial ℝ,
      (∀ i, (q i).natDegree ≤ m-1) ∧
      (∀ i j : Fin n, i.val+1 = j.val → ∀ k ≤ m-2,
        polyJet k (q i) (x i.succ) = polyJet k (q j) (x i.succ)) ∧
      (∀ (i : Fin n) (k : ℕ), k ≤ m-2 → Even (m+k) →
        (i.val = 0 → polyJet k (q i) (x 0) =
          iteratedDerivWithin (m+k) f (interval x) (x 0)) ∧
        (i.val+1 = n → polyJet k (q i) (x (Fin.last n)) =
          iteratedDerivWithin (m+k) f (interval x) (x (Fin.last n)))) ∧
      ∀ (i : Fin n) (t : ℝ), t ∈ Set.Icc (x i.castSucc) (x i.succ) →
        |iteratedDerivWithin m f (interval x) t - (q i).eval t| ≤ K * B * h ^ m

theorem spline_top_high (stability : H1) (approximation : H2) :
    ∀ m : ℕ, 2 ≤ m → ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ), 0 < n → ∀ x : Fin (n + 1) → ℝ, StrictMono x →
      ∀ f : ℝ → ℝ, ContDiffOn ℝ (2 * m) f (interval x) →
      ∀ p : Fin n → Polynomial ℝ, IsTypeIIInterpolant m x f p →
      ∀ h : ℝ, 0 < h → (∀ i : Fin n, x i.succ - x i.castSucc ≤ h) →
      ∀ B : ℝ, 0 ≤ B →
        (∀ t ∈ interval x, |iteratedDerivWithin (2 * m) f (interval x) t| ≤ B) →
        ∀ (i : Fin n) (t : ℝ), t ∈ Set.Icc (x i.castSucc) (x i.succ) →
          |iteratedDerivWithin m f (interval x) t - polyJet m (p i) t| ≤
            C * B * h ^ m := by
  intro m hm
  obtain ⟨A, hA, hs⟩ := stability m hm
  obtain ⟨K, hK, ha⟩ := approximation m hm
  refine ⟨A*K, by positivity, ?_⟩
  intro n hn x hx f hf p hp h hh hg B hB hb i t ht
  obtain ⟨q, hdeg, hmatch, hend, hq⟩ := ha n hn x hx f hf h hh hg B hB hb
  have bound := hs n hn x hx f hf p hp q ⟨hdeg, hmatch, hend⟩
    (K*B*h^m) (by positivity) hq i t ht
  simpa only [mul_assoc] using bound

theorem main : H1 → H2 → type_of% @OMA.S_mo_342881.main := by
  intro stability approximation m hm r hr
  let Estimate (j : ℕ) : Prop := ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ), 0 < n → ∀ x : Fin (n + 1) → ℝ, StrictMono x →
      ∀ f : ℝ → ℝ, ContDiffOn ℝ (2 * m) f (interval x) →
      ∀ p : Fin n → Polynomial ℝ, IsTypeIIInterpolant m x f p →
      ∀ h : ℝ, 0 < h → (∀ i : Fin n, x i.succ - x i.castSucc ≤ h) →
      ∀ B : ℝ, 0 ≤ B →
        (∀ t ∈ interval x, |iteratedDerivWithin (2 * m) f (interval x) t| ≤ B) →
        ∀ (i : Fin n) (t : ℝ), t ∈ Set.Icc (x i.castSucc) (x i.succ) →
          |iteratedDerivWithin j f (interval x) t - polyJet j (p i) t| ≤
            C * B * h ^ (2 * m - j)
  change Estimate r
  refine Nat.decreasingInduction (motive := fun j _ => Estimate j) ?_ ?_ hr
  · intro j hj step
    obtain ⟨C, hC, bound⟩ := step
    refine ⟨(3 : ℝ) ^ j * C, by positivity, ?_⟩
    intro n hn x hx f hf p hp h hh hhMesh B hB hBTop i t ht
    have hD : 0 ≤ C * B * h ^ (2 * m - (j + 1)) := by positivity
    have hexp : 2 * m - j = (2 * m - (j + 1)) + 1 := by omega
    calc
      _ ≤ (3 : ℝ) ^ j * h * (C * B * h ^ (2 * m - (j + 1))) :=
        transfer_error_bound m hm j hj n hn x hx f hf p hp h hh hhMesh
          (C * B * h ^ (2 * m - (j + 1))) hD
          (bound n hn x hx f hf p hp h hh hhMesh B hB hBTop) i t ht
      _ = (3 : ℝ) ^ j * C * B * h ^ (2 * m - j) := by
        rw [hexp, pow_succ]
        ring
  · by_cases hm₂ : 2 ≤ m
    · simpa only [Estimate, show 2 * m - m = m by omega] using
        spline_top_high stability approximation m hm₂
    · have hm₁ : m = 1 := by omega
      subst m
      refine ⟨1, by norm_num, ?_⟩
      intro n hn x hx f hf p hp h hh hmesh B hB hBTop i t ht
      simpa [mul_comm] using typeII_order_one_bound hn hx hf hp hmesh hB hBTop ht

end OMA.R_mo_342881_R1
