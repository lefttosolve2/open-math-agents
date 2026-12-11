import OMAStatements.S_mo_314983

/-!
It suffices to construct universal sets at dyadic vertex counts and for connected
edge-maximal graphs. Isolated padding vertices can be placed strictly beyond a
vertical line containing the original drawing on its other side. Restricting a
larger drawing can only remove crossings, and dyadic rounding loses at most a
factor of four in the normalized point count.
-/

namespace OMA.R_mo_314983_R1

open OMA.S_mo_314983 Filter
open scoped Topology

private theorem edgeInterior_map {n m : ℕ} (i : Fin n ↪ Fin m)
    (p : Fin m → Plane) (e : Sym2 (Fin n)) :
    edgeInterior p (e.map i) = edgeInterior (p ∘ i) e := by
  induction e using Sym2.ind with
  | _ a b => rfl

private theorem restrict_drawing {n m : ℕ} (i : Fin n ↪ Fin m)
    {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)} (hGH : G.map i ≤ H)
    {p : Fin m → Plane} (hp : IsOnePlaneDrawing H p) : IsOnePlaneDrawing G (p ∘ i) := by
  have he (e : Sym2 (Fin n)) (h : e ∈ G.edgeSet) : e.map i ∈ H.edgeSet := by
    apply SimpleGraph.edgeSet_mono hGH
    rw [SimpleGraph.edgeSet_map]
    exact ⟨e, h, rfl⟩
  have hi : Function.Injective (Sym2.map (i : Fin n → Fin m)) := Sym2.map.injective i.injective
  refine ⟨hp.1.comp i.injective, fun e hmem => ?_⟩
  obtain ⟨hd, hc⟩ := hp.2 _ (he e hmem)
  constructor
  · rw [← edgeInterior_map]
    exact hd.mono_right (Set.range_comp_subset_range _ _)
  · apply le_trans (Set.ncard_le_ncard_of_injOn (Sym2.map i) ?_ hi.injOn) hc
    intro f hf
    exact ⟨he f hf.1, fun h => hf.2.1 (hi h), by simpa only [edgeInterior_map] using hf.2.2⟩

private theorem pad_drawing {n m : ℕ} (h : n ≤ m) {G : SimpleGraph (Fin n)}
    {p : Fin n → Plane} (hp : IsOnePlaneDrawing G p) :
    ∃ q : Fin m → Plane, IsOnePlaneDrawing (G.map (Fin.castLEEmb h)) q := by
  classical
  let B : ℝ := ∑ u : Fin n, |p u 0|
  have hpB (u : Fin n) : p u 0 ≤ B :=
    (le_abs_self _).trans (Finset.single_le_sum (fun v _ => abs_nonneg (p v 0)) (Finset.mem_univ u))
  let i := Fin.castLEEmb h
  let q (u : Fin m) : Plane :=
    if hu : u.val < n then p ⟨u.val, hu⟩ else EuclideanSpace.single 0 (B + 1 + u.val)
  have hqi (u : Fin n) : q (i u) = p u := by simp [q, i, u.isLt]
  have hsmall {u : Fin m} (hu : u.val < n) : q u 0 ≤ B := by simpa [q, hu] using hpB ⟨u.val, hu⟩
  have hlarge {u : Fin m} (hu : ¬ u.val < n) : q u 0 = B + 1 + u.val := by simp [q, hu]
  have hright {u : Fin m} (hu : ¬ u.val < n) : B < q u 0 := by
    rw [hlarge hu]
    linarith [Nat.cast_nonneg (α := ℝ) u.val]
  have hedge (e : Sym2 (Fin n)) : edgeInterior q (i.sym2Map e) = edgeInterior p e := by
    change edgeInterior q (e.map i) = edgeInterior p e
    rw [edgeInterior_map, show q ∘ i = p from funext hqi]
  have hleft (e : Sym2 (Fin n)) {x : Plane} (hx : x ∈ edgeInterior p e) : x 0 ≤ B := by
    induction e using Sym2.ind with
    | _ u v =>
      change x ∈ openSegment ℝ (p u) (p v) at hx
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
      change a * p u 0 + b * p v 0 ≤ B
      calc
        _ ≤ a * B + b * B := add_le_add (mul_le_mul_of_nonneg_left (hpB u) ha.le)
          (mul_le_mul_of_nonneg_left (hpB v) hb.le)
        _ = B := by rw [← add_mul, hab, one_mul]
  refine ⟨q, ?_, ?_⟩
  · intro u v huv
    have hval := congrArg (fun x : Plane => x 0) huv
    by_cases hu : u.val < n <;> by_cases hv : v.val < n
    · have heq : (⟨u.val, hu⟩ : Fin n) = ⟨v.val, hv⟩ := hp.1 (by simpa [q, hu, hv] using huv)
      exact Fin.ext (congrArg (fun w : Fin n => w.val) heq)
    · exact ((hsmall hu).not_gt (hval ▸ hright hv)).elim
    · exact ((hsmall hv).not_gt (hval ▸ hright hu)).elim
    · rw [hlarge hu, hlarge hv] at hval
      apply Fin.ext
      exact_mod_cast (show (u.val : ℝ) = v.val by linarith)
  · intro e he
    rw [SimpleGraph.edgeSet_map] at he
    obtain ⟨e, he, rfl⟩ := he
    obtain ⟨hd, hc⟩ := hp.2 e he
    constructor
    · rw [Set.disjoint_left]
      intro x hx hqx
      obtain ⟨u, rfl⟩ := hqx
      rw [hedge] at hx
      by_cases hu : u.val < n
      · rw [show q u = p ⟨u.val, hu⟩ by simp [q, hu]] at hx
        exact Set.disjoint_left.mp hd hx ⟨(⟨u.val, hu⟩ : Fin n), rfl⟩
      · exact (hleft e hx).not_gt (hright hu)
    · let C := {f ∈ G.edgeSet | f ≠ e ∧ (edgeInterior p e ∩ edgeInterior p f).Nonempty}
      refine (Set.ncard_le_ncard (t := i.sym2Map '' C) ?_).trans ?_
      · intro f hf
        obtain ⟨f, hmem, rfl⟩ := SimpleGraph.edgeSet_map i G ▸ hf.1
        have hcross := hf.2.2
        change (edgeInterior q (i.sym2Map e) ∩ edgeInterior q (i.sym2Map f)).Nonempty at hcross
        rw [hedge e, hedge f] at hcross
        exact ⟨f, ⟨hmem, fun h => hf.2.1 (congrArg i.sym2Map h), hcross⟩, rfl⟩
      · exact (Set.ncard_image_le (s := C)).trans hc

/-- Dyadic universal sets for connected graphs maximal under adding drawable edges. -/
def H1 : Prop :=
  ∃ U : ℕ → Finset Plane,
    Tendsto (fun k : ℕ => ((U k).card : ℝ) / ((2 ^ k : ℕ) : ℝ) ^ 2) atTop (𝓝 0) ∧
    ∀ (k : ℕ) (G : SimpleGraph (Fin (2 ^ k))), G.Connected →
      (∀ H : SimpleGraph (Fin (2 ^ k)), G ≤ H →
        (∃ p, IsOnePlaneDrawing H p) → H = G) →
      (∃ p, IsOnePlaneDrawing G p) →
      ∃ p, IsOnePlaneDrawing G p ∧ ∀ v, p v ∈ U k

/-- A drawable nonempty graph can be augmented by edges to a connected drawable graph. -/
def H2 : Prop := ∀ (n : ℕ), 0 < n → ∀ G : SimpleGraph (Fin n),
  (∃ p, IsOnePlaneDrawing G p) →
  ∃ H : SimpleGraph (Fin n), G ≤ H ∧ H.Connected ∧ ∃ p, IsOnePlaneDrawing H p

private theorem dyadic_bound {U : ℕ → Finset Plane}
    (hU : Tendsto (fun k : ℕ => ((U k).card : ℝ) / ((2 ^ k : ℕ) : ℝ) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ((U (Nat.log 2 n + 1)).card : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => Nat.log 2 n + 1) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro k
    refine ⟨2 ^ k, fun n hn => ?_⟩
    have hk := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
    omega
  have hupper := (hU.comp hlog).const_mul (4 : ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using hupper)
  · exact Eventually.of_forall fun n => by positivity
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hb : 2 ^ (Nat.log 2 n + 1) ≤ 2 * n := by
      rw [pow_succ']
      exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    have hbR : ((2 ^ (Nat.log 2 n + 1) : ℕ) : ℝ) ≤ 2 * n := by exact_mod_cast hb
    have hpR : 0 < ((2 ^ (Nat.log 2 n + 1) : ℕ) : ℝ) := by positivity
    have hs : ((2 ^ (Nat.log 2 n + 1) : ℕ) : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hbR)
        (show 0 ≤ 2 * (n : ℝ) + ((2 ^ (Nat.log 2 n + 1) : ℕ) : ℝ) by positivity)]
    dsimp only [Function.comp_apply, Pi.mul_apply]
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (sq_pos_of_pos hnR) (sq_pos_of_pos hpR)).2
    calc
      _ ≤ ((U (Nat.log 2 n + 1)).card : ℝ) * (4 * (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by ring

theorem main : H1 → H2 → type_of% @OMA.S_mo_314983.main := by
  intro h₁ h₂
  obtain ⟨U, hU, huniv⟩ := h₁
  refine ⟨fun n => U (Nat.log 2 n + 1), dyadic_bound hU, fun n G ⟨p, hp⟩ => ?_⟩
  let k := Nat.log 2 n + 1
  have hn : n ≤ 2 ^ k := by
    by_cases h : n = 0
    · simp [h]
    · exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  obtain ⟨q, hq⟩ := pad_drawing hn hp
  obtain ⟨J, hJ, hc, hjdraw⟩ := h₂ (2 ^ k) (by positivity) _ ⟨q, hq⟩
  let S := {K : SimpleGraph (Fin (2 ^ k)) | ∃ r, IsOnePlaneDrawing K r}
  obtain ⟨K, hJK, hmax⟩ := (Set.toFinite S).exists_le_maximal hjdraw
  obtain ⟨r, hr, hrU⟩ := huniv k K (hc.mono hJK)
    (fun H hKH hH => le_antisymm (hmax.2 hH hKH) hKH) hmax.1
  exact ⟨r ∘ Fin.castLEEmb hn, restrict_drawing _ (hJ.trans hJK) hr, fun v => hrU _⟩

end OMA.R_mo_314983_R1
