import OMAStatements.S_mo_293235

open OMA.S_mo_293235

namespace OMA.P_mo_293235

-- ============================================================================
-- Section 1: Part 1 — Non-Finite Product Counterexamples & Differential Exactness
-- ============================================================================

private theorem part1_prod_canon (kY : Int) (m d : Nat) :
    (prodCanonClass kY m d = pullbackCanonClass kY ↔ d = m + 1) ∧
    (2 ≤ m → prodCanonClass kY m (m + 1) = pullbackCanonClass kY ∧ 1 ≤ m - 1) := by
  constructor
  · unfold prodCanonClass pullbackCanonClass hypersurfaceCanonDeg
    constructor
    · intro h
      have h2 := congrArg Prod.snd h
      dsimp only at h2
      omega
    · intro h
      subst h
      have h0 : ((m + 1 : Nat) : Int) - (m : Int) - 1 = 0 := by omega
      rw [h0]
  · intro hm
    refine ⟨?_, by omega⟩
    unfold prodCanonClass pullbackCanonClass hypersurfaceCanonDeg
    have h0 : ((m + 1 : Nat) : Int) - (m : Int) - 1 = 0 := by omega
    rw [h0]

private theorem part1_diff_exact (R : Type) [CommRing R] (a b : Nat) :
    (∀ v1 v2 : Fin a → R, prodDiffPullback a b v1 = prodDiffPullback a b v2 → v1 = v2) ∧
    (∀ u : Fin b → R, ∃ w : Fin (a + b) → R, prodDiffRelProj a b w = u) ∧
    (∀ w : Fin (a + b) → R,
      prodDiffRelProj a b w = (fun _ => 0) ↔ ∃ v : Fin a → R, prodDiffPullback a b v = w) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v1 v2 heq
    funext i
    have h := congrFun heq ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right a b)⟩
    unfold prodDiffPullback at h
    simp only [i.2, ↓reduceDIte] at h
    exact h
  · intro u
    refine ⟨fun i => if h : i.1 < a then 0 else u ⟨i.1 - a, by omega⟩, ?_⟩
    funext j
    unfold prodDiffRelProj
    have hnot : ¬ (a + j.1 < a) := by omega
    simp only [hnot, ↓reduceDIte]
    have hsub : a + j.1 - a = j.1 := by omega
    have hfin : (⟨a + j.1 - a, by omega⟩ : Fin b) = j := Fin.ext hsub
    rw [hfin]
  · intro w
    constructor
    · intro hzero
      refine ⟨fun i => w ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right a b)⟩, ?_⟩
      funext k
      unfold prodDiffPullback
      by_cases hk : k.1 < a
      · simp only [hk, ↓reduceDIte]
      · simp only [hk, ↓reduceDIte]
        have hj_lt : k.1 - a < b := by omega
        have h0 := congrFun hzero ⟨k.1 - a, hj_lt⟩
        unfold prodDiffRelProj at h0
        have hadd : a + (k.1 - a) = k.1 := by omega
        have hfin : (⟨a + (k.1 - a), Nat.add_lt_add_left hj_lt a⟩ : Fin (a + b)) = k := Fin.ext hadd
        rw [hfin] at h0
        exact h0.symm
    · rintro ⟨v, rfl⟩
      funext j
      unfold prodDiffRelProj prodDiffPullback
      have hnot : ¬ (a + j.1 < a) := by omega
      simp only [hnot, ↓reduceDIte]

private theorem part1_fermat_smooth (R : Type) [CommRing R] (m : Nat) (x : Fin (m + 1) → R)
    (hchar : ∀ r : R, ((m + 1 : Nat) : R) * r ^ m = 0 → r = 0)
    (hne : ∃ i : Fin (m + 1), x i ≠ 0) :
    ∃ i : Fin (m + 1), fermatGrad m (m + 1) x i ≠ 0 := by
  rcases hne with ⟨i, hi⟩
  refine ⟨i, fun h0 => hi ?_⟩
  unfold fermatGrad at h0
  exact hchar (x i) h0

-- ============================================================================
-- Section 2: Part 2 — Laplace Determinant, Blowup Jacobian & 1D Power Map
-- ============================================================================

private theorem part2_det_two (R : Type) [CommRing R] (a b c d : R) :
    matDet (fun i j : Fin 2 =>
      if i.1 = 0 then (if j.1 = 0 then a else b)
      else (if j.1 = 0 then c else d)) = a * d - b * c := by
  have hrange2 : List.finRange 2 = [⟨0, by omega⟩, ⟨1, by omega⟩] := rfl
  have hrange1 : List.finRange 1 = [⟨0, by omega⟩] := rfl
  have hs0 : altSign (R := R) 0 = 1 := rfl
  have hs1 : altSign (R := R) 1 = -1 := rfl
  unfold matDet
  rw [hrange2]
  simp only [List.foldl_cons, List.foldl_nil]
  unfold matDet
  rw [hrange1]
  simp only [List.foldl_cons, List.foldl_nil]
  unfold matDet
  simp only [deleteRow0Col, Nat.not_lt_zero, Nat.zero_lt_one, ↓reduceDIte,
             Nat.zero_add, Nat.one_ne_zero, ↓reduceIte]
  rw [hs0, hs1, zero_add, zero_add, zero_add, one_mul, one_mul, one_mul,
      mul_one, mul_one, neg_one_mul, neg_mul, sub_eq_add_neg]

private theorem foldl_add_zero_tail {R : Type} [CommRing R] {α : Type}
    (l : List α) (f : α → R) (acc : R) (hf : ∀ x ∈ l, f x = 0) :
    l.foldl (fun a x => a + f x) acc = acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.foldl_cons]
      rw [hf x List.mem_cons_self, add_zero]
      exact ih acc (fun y hy => hf y (List.mem_cons_of_mem x hy))

private theorem foldl_mul_left_pull {R : Type} [CommRing R] {α : Type}
    (l : List α) (f : α → R) (c : R) :
    l.foldl (fun acc x => acc * f x) c = c * l.foldl (fun acc x => acc * f x) 1 := by
  induction l generalizing c with
  | nil => simp only [List.foldl_nil, mul_one]
  | cons x xs ih =>
      simp only [List.foldl_cons, one_mul]
      rw [ih (c * f x), ih (f x), mul_assoc]

private theorem matDet_lower_tri {R : Type} [CommRing R] :
    ∀ {k : Nat} (M : Fin k → Fin k → R),
      (∀ i j : Fin k, i.1 < j.1 → M i j = 0) →
      matDet M = (List.finRange k).foldl (fun acc i => acc * M i i) 1
  | 0, _, _ => rfl
  | k + 1, M, htri => by
      unfold matDet
      have hfin : List.finRange (k + 1) = ⟨0, Nat.zero_lt_succ k⟩ :: (List.finRange k).map Fin.succ := by
        exact List.finRange_succ
      rw [hfin]
      have hs0 : altSign (R := R) 0 = 1 := rfl
      simp only [List.foldl_cons, zero_add, hs0, one_mul]
      have htail_zero : ∀ j ∈ (List.finRange k).map Fin.succ,
          altSign (R := R) j.1 * M ⟨0, Nat.zero_lt_succ k⟩ j * matDet (deleteRow0Col j M) = 0 := by
        intro j hj
        rcases List.mem_map.mp hj with ⟨j', _, rfl⟩
        have hlt : (0 : Nat) < j'.1 + 1 := Nat.zero_lt_succ j'.1
        rw [htri ⟨0, Nat.zero_lt_succ k⟩ j'.succ hlt, mul_zero, zero_mul]
      rw [foldl_add_zero_tail _ _ _ htail_zero]
      have hsub_tri : ∀ r c : Fin k, r.1 < c.1 → deleteRow0Col ⟨0, Nat.zero_lt_succ k⟩ M r c = 0 := by
        intro r c hrc
        unfold deleteRow0Col
        simp only [Nat.not_lt_zero, ↓reduceDIte]
        exact htri ⟨r.1 + 1, Nat.add_lt_add_right r.2 1⟩ ⟨c.1 + 1, Nat.add_lt_add_right c.2 1⟩
          (Nat.add_lt_add_right hrc 1)
      rw [matDet_lower_tri (deleteRow0Col ⟨0, Nat.zero_lt_succ k⟩ M) hsub_tri]
      rw [List.foldl_map, foldl_mul_left_pull (List.finRange k) (fun i => M i.succ i.succ)]
      congr 1

private theorem map_val_finRange : ∀ n : Nat, (List.finRange n).map Fin.val = List.range n
  | 0 => rfl
  | n + 1 => by
      rw [List.finRange_succ, List.map_cons, List.map_map, List.range_succ_eq_map]
      congr 1
      have hcomp : Fin.val ∘ Fin.succ = (Nat.succ ∘ Fin.val : Fin n → Nat) := rfl
      rw [hcomp, ← List.map_map, map_val_finRange n]

private theorem foldl_finRange_eq_range {R : Type} [CommRing R] (n : Nat) (f : Nat → R) :
    (List.finRange n).foldl (fun acc i => acc * f i.1) 1 =
    (List.range n).foldl (fun acc i => acc * f i) 1 := by
  rw [← map_val_finRange n, List.foldl_map]

private theorem foldl_step_pow {R : Type} [CommRing R] (a : Nat) (u : R) :
    ∀ m : Nat,
      (List.range m).foldl (fun acc i => acc * (if i ≤ a then (1 : R) else u)) 1 =
      u ^ (m - min m (a + 1)) := by
  intro m
  induction m with
  | zero =>
      simp only [List.range_zero, List.foldl_nil, Nat.zero_sub, pow_zero]
  | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      by_cases hk : k ≤ a
      · simp only [hk, ↓reduceIte, mul_one]
        have h1 : k + 1 - min (k + 1) (a + 1) = 0 := by omega
        have h2 : k - min k (a + 1) = 0 := by omega
        rw [h1, h2]
      · simp only [hk, ↓reduceIte]
        have h1 : k + 1 - min (k + 1) (a + 1) = (k - min k (a + 1)) + 1 := by omega
        rw [h1, pow_succ]

private theorem part2_blowup_jac (R : Type) [CommRing R] (n c : Nat) (u : R) (t : Fin n → R)
    (hc2 : 2 ≤ c) (hcn : c ≤ n) :
    matDet (blowupChartJac n c u t) = u ^ (c - 1) ∧ 1 ≤ c - 1 := by
  refine ⟨?_, by omega⟩
  have htri : ∀ i j : Fin n, i.1 < j.1 → blowupChartJac n c u t i j = 0 := by
    intro i j hij
    unfold blowupChartJac
    by_cases hi : i.1 ≤ n - c
    · have hne : i.1 ≠ j.1 := by omega
      simp only [hi, hne, ↓reduceIte]
    · have hne1 : j.1 ≠ i.1 := by omega
      have hne2 : j.1 ≠ n - c := by omega
      simp only [hi, hne1, hne2, ↓reduceIte]
  rw [matDet_lower_tri (blowupChartJac n c u t) htri]
  have hdiag : ∀ (l : List (Fin n)) (acc : R),
      l.foldl (fun acc i => acc * blowupChartJac n c u t i i) acc =
      l.foldl (fun acc i => acc * (if i.1 ≤ n - c then (1 : R) else u)) acc := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons x xs ih =>
        intro acc
        simp only [List.foldl_cons]
        have heq : blowupChartJac n c u t x x = if x.1 ≤ n - c then (1 : R) else u := by
          unfold blowupChartJac
          by_cases hx : x.1 ≤ n - c
          · simp only [hx, ↓reduceIte]
          · simp only [hx, ↓reduceIte]
        rw [heq]
        exact ih _
  rw [hdiag (List.finRange n) 1, foldl_finRange_eq_range n (fun i => if i ≤ n - c then (1 : R) else u),
      foldl_step_pow (n - c) u n]
  have hexp : n - min n (n - c + 1) = c - 1 := by omega
  rw [hexp]

private theorem part2_power_map (R : Type) [CommRing R] (k : Nat)
    (h10 : (1 : R) ≠ 0) (hk : 1 ≤ k) :
    powerMapDeriv k (0 : R) ≠ 0 ↔ k = 1 := by
  unfold powerMapDeriv
  constructor
  · intro hne
    by_cases hk1 : k = 1
    · exact hk1
    · exfalso
      apply hne
      have hsub : k - 1 = (k - 2) + 1 := by omega
      rw [hsub, pow_succ, mul_zero, mul_zero]
  · intro hk1
    subst hk1
    simp only [Nat.cast_one, Nat.sub_self, pow_zero, mul_one]
    exact h10

-- ============================================================================
-- Section 3: Part 3 — Complete Riemann-Hurwitz Classification for Curves
-- ============================================================================

private theorem part3_riemann_hurwitz (g1 g2 d ramDeg : Nat) (hd : 1 ≤ d) :
    (g2 = 0 → riemannHurwitz g1 0 d 0 → d = 1 ∧ g1 = 0) ∧
    (g2 = 1 → (riemannHurwitz g1 1 d 0 ↔ g1 = 1)) ∧
    (2 ≤ g2 → riemannHurwitz g1 g2 d 0 →
      g1 = d * (g2 - 1) + 1 ∧ g2 ≤ g1 ∧ (g1 = g2 ↔ d = 1)) ∧
    (1 ≤ ramDeg → riemannHurwitz g1 g2 d ramDeg →
      (d : Int) * (2 * (g2 : Int) - 2) < 2 * (g1 : Int) - 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ hrh
    unfold riemannHurwitz at hrh
    have hmul : (d : Int) * (2 * ((0 : Nat) : Int) - 2) = -(2 * (d : Int)) := by omega
    rw [hmul] at hrh
    omega
  · intro _
    unfold riemannHurwitz
    have hmul : (d : Int) * (2 * ((1 : Nat) : Int) - 2) = 0 := by
      have : (2 : Int) * ((1 : Nat) : Int) - 2 = 0 := rfl
      rw [this, Int.mul_zero]
    rw [hmul]
    omega
  · intro hg2 hrh
    unfold riemannHurwitz at hrh
    have hpos : 1 ≤ g2 - 1 := by omega
    have hcast : ((g2 - 1 : Nat) : Int) = (g2 : Int) - 1 := by omega
    have hprod_int : (d : Int) * (2 * (g2 : Int) - 2) = 2 * ((d * (g2 - 1) : Nat) : Int) := by
      have h1 : (2 : Int) * (g2 : Int) - 2 = 2 * ((g2 - 1 : Nat) : Int) := by omega
      rw [h1, ← Int.mul_assoc, Int.mul_comm (d : Int) 2, Int.mul_assoc, Int.natCast_mul]
    rw [hprod_int] at hrh
    have hg1_eq : g1 = d * (g2 - 1) + 1 := by omega
    have hg2_le : g2 ≤ g1 := by
      have h1 : 1 * (g2 - 1) ≤ d * (g2 - 1) := Nat.mul_le_mul_right (g2 - 1) hd
      omega
    refine ⟨hg1_eq, hg2_le, ?_⟩
    constructor
    · intro heq
      have hmul_eq : d * (g2 - 1) = 1 * (g2 - 1) := by omega
      exact Nat.eq_of_mul_eq_mul_right hpos hmul_eq
    · intro hd1
      subst hd1
      omega
  · intro hram hrh
    unfold riemannHurwitz at hrh
    omega

-- ============================================================================
-- Section 4: Part 4 — Smooth Fibration K-Triviality Obstructions
-- ============================================================================

private theorem part4_fibration_obstructions (m g d : Nat) :
    (1 ≤ m → projSpaceCanonDeg m ≠ 0) ∧
    (curveCanonDeg g = 0 ↔ g = 1) ∧
    (2 ≤ m → (hypersurfaceCanonDeg m d = 0 ↔ d = m + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hm; unfold projSpaceCanonDeg; omega
  · unfold curveCanonDeg; omega
  · intro _; unfold hypersurfaceCanonDeg; omega

end OMA.P_mo_293235

open OMA.P_mo_293235 in
theorem OMA.solution : type_of% @OMA.S_mo_293235.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro kY m d; exact part1_prod_canon kY m d
  · intro R _ a b; exact part1_diff_exact R a b
  · intro R _ m x hchar hne; exact part1_fermat_smooth R m x hchar hne
  · intro R _ a b c d; exact part2_det_two R a b c d
  · intro R _ n c u t hc2 hcn; exact part2_blowup_jac R n c u t hc2 hcn
  · intro R _ k h10 hk; exact part2_power_map R k h10 hk
  · intro g1 g2 d ramDeg hd; exact part3_riemann_hurwitz g1 g2 d ramDeg hd
  · intro m g d; exact part4_fibration_obstructions m g d
