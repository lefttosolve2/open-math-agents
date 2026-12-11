import OMAStatements.S_mo_358259

/-!
# Proof of Degree and Global Sections of a Determinant Divisor Along a Pencil (mo-358259)

Zero extra imports beyond `OMAStatements.S_mo_358259`.
-/

namespace OMA.S_mo_358259

/-! ## Finite Integer Sum Helpers -/

private theorem finIntSum_add : ∀ (r : Nat) (f g : Fin r → Int),
    finIntSum r (fun i => f i + g i) = finIntSum r f + finIntSum r g
  | 0, _, _ => rfl
  | r + 1, f, g => by
      simp only [finIntSum]
      rw [finIntSum_add r]
      ring

private theorem finIntSum_sub : ∀ (r : Nat) (f g : Fin r → Int),
    finIntSum r (fun i => f i - g i) = finIntSum r f - finIntSum r g
  | 0, _, _ => rfl
  | r + 1, f, g => by
      simp only [finIntSum]
      rw [finIntSum_sub r]
      ring

private theorem finIntSum_const : ∀ (r : Nat) (c : Int),
    finIntSum r (fun _ => c) = (r : Int) * c
  | 0, _ => by simp [finIntSum]
  | r + 1, c => by
      simp only [finIntSum]
      rw [finIntSum_const r c]
      push_cast
      ring

private theorem finIntSum_nonneg : ∀ (r : Nat) (f : Fin r → Int),
    (∀ i, 0 ≤ f i) → 0 ≤ finIntSum r f
  | 0, _, _ => le_refl 0
  | r + 1, f, hf => by
      simp only [finIntSum]
      have h1 : 0 ≤ finIntSum r (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) :=
        finIntSum_nonneg r _ (fun i => hf ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
      have h2 : 0 ≤ f ⟨r, Nat.lt_succ_self r⟩ := hf ⟨r, Nat.lt_succ_self r⟩
      omega

private theorem finIntSum_eq_zero_of_nonneg : ∀ (r : Nat) (f : Fin r → Int),
    (∀ i, 0 ≤ f i) → finIntSum r f = 0 → ∀ i, f i = 0
  | 0, _, _, _, i => Fin.elim0 i
  | r + 1, f, hf, h0, i => by
      simp only [finIntSum] at h0
      have h1 : 0 ≤ finIntSum r (fun j => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩) :=
        finIntSum_nonneg r _ (fun j => hf ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
      have h2 : 0 ≤ f ⟨r, Nat.lt_succ_self r⟩ := hf ⟨r, Nat.lt_succ_self r⟩
      have hsum0 : finIntSum r (fun j => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = 0 := by omega
      have hlast0 : f ⟨r, Nat.lt_succ_self r⟩ = 0 := by omega
      if hi : i.1 < r then
        exact finIntSum_eq_zero_of_nonneg r
          (fun j => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
          (fun j => hf ⟨j.1, Nat.lt_succ_of_lt j.2⟩) hsum0 ⟨i.1, hi⟩
      else
        have heq : i = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (by dsimp only; omega)
        rw [heq]
        exact hlast0

private theorem finIntSum_nonneg_eq_one : ∀ (r : Nat) (f : Fin r → Int),
    (∀ i, 0 ≤ f i) → finIntSum r f = 1 →
    ∃ i : Fin r, ∀ j : Fin r, f j = if j = i then 1 else 0
  | 0, _, _, h1 => by simp [finIntSum] at h1
  | r + 1, f, hf, h1 => by
      simp only [finIntSum] at h1
      set f' : Fin r → Int := fun u => f ⟨u.1, Nat.lt_succ_of_lt u.2⟩
      set a : Int := f ⟨r, Nat.lt_succ_self r⟩
      change finIntSum r f' + a = 1 at h1
      have hf' : ∀ u, 0 ≤ f' u := fun u => hf ⟨u.1, Nat.lt_succ_of_lt u.2⟩
      have hs' : 0 ≤ finIntSum r f' := finIntSum_nonneg r f' hf'
      have ha : 0 ≤ a := hf ⟨r, Nat.lt_succ_self r⟩
      if ha0 : a = 0 then
        have hs1 : finIntSum r f' = 1 := by omega
        rcases finIntSum_nonneg_eq_one r f' hf' hs1 with ⟨i, hi⟩
        refine ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, ?_⟩
        intro j
        if hj : j.1 < r then
          have hj' := hi ⟨j.1, hj⟩
          dsimp only [f'] at hj'
          have hiff : (j = ⟨i.1, Nat.lt_succ_of_lt i.2⟩) ↔ (⟨j.1, hj⟩ = i) := by
            cases j; cases i; simp only [Fin.mk.injEq]
          if heq : j = ⟨i.1, Nat.lt_succ_of_lt i.2⟩ then
            rw [if_pos heq]
            rw [if_pos (hiff.mp heq)] at hj'
            exact hj'
          else
            rw [if_neg heq]
            rw [if_neg (fun h => heq (hiff.mpr h))] at hj'
            exact hj'
        else
          have hjeq : j = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (by dsimp only; omega)
          have hne : j ≠ ⟨i.1, Nat.lt_succ_of_lt i.2⟩ := by
            intro heq
            have : j.1 = i.1 := congrArg Fin.val heq
            omega
          rw [if_neg hne, hjeq]
          exact ha0
      else
        have ha1 : a = 1 := by omega
        have hs0 : finIntSum r f' = 0 := by omega
        have hf'0 : ∀ u : Fin r, f' u = 0 := finIntSum_eq_zero_of_nonneg r f' hf' hs0
        refine ⟨⟨r, Nat.lt_succ_self r⟩, ?_⟩
        intro j
        if hj : j.1 < r then
          have hne : j ≠ ⟨r, Nat.lt_succ_self r⟩ := by
            intro heq
            have : j.1 = r := congrArg Fin.val heq
            omega
          rw [if_neg hne]
          exact hf'0 ⟨j.1, hj⟩
        else
          have hjeq : j = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (by dsimp only; omega)
          rw [if_pos hjeq, hjeq]
          exact ha1

/-! ## Line Bundle Cohomology Helpers -/

private theorem posPart_nonneg (z : Int) : 0 ≤ posPart z := by
  unfold posPart
  if h : 0 ≤ z then
    rw [if_pos h]
    exact h
  else
    rw [if_neg h]

private theorem posPart_sub_neg (z : Int) : posPart z - posPart (-z) = z := by
  unfold posPart
  if h : 0 ≤ z then
    if h0 : z = 0 then
      subst h0
      simp
    else
      have hn : ¬ (0 ≤ -z) := by omega
      rw [if_pos h, if_neg hn]
      omega
  else
    have hp : 0 ≤ -z := by omega
    rw [if_neg h, if_pos hp]
    omega

private theorem lineH0_sub_lineH1 (a : Int) : lineH0 a - lineH1 a = a + 1 := by
  unfold lineH0 lineH1
  have h : -a - 1 = -(a + 1) := by ring
  rw [h]
  exact posPart_sub_neg (a + 1)

private theorem lineH1_eq_zero_iff (a : Int) : lineH1 a = 0 ↔ -1 ≤ a := by
  unfold lineH1 posPart
  if h : 0 ≤ -a - 1 then
    rw [if_pos h]
    omega
  else
    rw [if_neg h]
    omega

private theorem lineH0_of_ge_neg1 {a : Int} (ha : -1 ≤ a) : lineH0 a = a + 1 := by
  unfold lineH0 posPart
  have h : 0 ≤ a + 1 := by omega
  rw [if_pos h]

private theorem detDeg_lineBundle (d : Int) : detDeg (lineBundle d) = d := by
  unfold detDeg lineBundle
  simp [finIntSum]

private theorem bundleH0_lineBundle (d : Int) : bundleH0 (lineBundle d) = lineH0 d := by
  unfold bundleH0 lineBundle
  simp [finIntSum]

private theorem bundleH1_lineBundle (d : Int) : bundleH1 (lineBundle d) = lineH1 d := by
  unfold bundleH1 lineBundle
  simp [finIntSum]

/-! ## Part 1: Birkhoff–Grothendieck Riemann–Roch, Twisting, and Additive Shift -/

private theorem bg_riemann_roch (r : Nat) (E : P1Bundle r) :
    bundleChi E = detDeg E + (r : Int) := by
  unfold bundleChi bundleH0 bundleH1 detDeg
  rw [← finIntSum_sub]
  have hfun : (fun j => lineH0 (E.splits j) - lineH1 (E.splits j)) =
      (fun j => E.splits j + 1) := by
    funext j
    exact lineH0_sub_lineH1 (E.splits j)
  rw [hfun, finIntSum_add, finIntSum_const]
  ring

private theorem twist_formulas (r : Nat) (E : P1Bundle r) (m : Int) :
    detDeg (bundleTwist E m) = detDeg E + (r : Int) * m ∧
    bundleChi (bundleTwist E m) = bundleChi E + (r : Int) * m := by
  have hdet : detDeg (bundleTwist E m) = detDeg E + (r : Int) * m := by
    unfold detDeg bundleTwist
    dsimp only
    rw [finIntSum_add, finIntSum_const]
  refine ⟨hdet, ?_⟩
  rw [bg_riemann_roch, bg_riemann_roch, hdet]
  ring

private theorem part1_proof : Part1 := by
  refine ⟨bg_riemann_roch, twist_formulas, ?_, ?_⟩
  · intro r E E' hchi
    rw [bg_riemann_roch, bg_riemann_roch] at hchi
    omega
  · intro g p E0 Ed d h0 hd
    unfold IsPencilPushforward curveChi at h0 hd
    rw [bg_riemann_roch] at h0 hd
    omega

/-! ## Part 2: Exact Degree Formula `d - (g + p)` and Riemann–Hurwitz -/

private theorem pencil_detDeg (g p : Nat) (d : Int) (E : P1Bundle (p + 1))
    (hE : IsPencilPushforward g p d E) :
    detDeg E = d - ((g : Int) + (p : Int)) := by
  unfold IsPencilPushforward curveChi at hE
  rw [bg_riemann_roch] at hE
  push_cast at hE
  omega

private theorem part2_proof : Part2 := by
  refine ⟨pencil_detDeg, ?_, ?_⟩
  · intro g p E0 R h0 hRH
    have hd0 := pencil_detDeg g p 0 E0 h0
    push_cast at hRH
    omega
  · intro g p d R E hE hRH
    have hd := pencil_detDeg g p d E hE
    unfold detLineBundle
    rw [detDeg_lineBundle]
    push_cast at hRH
    omega

/-! ## Part 3: Exact Cohomology `h^0(|α|, i^* N_d)`, `h^1(|α|, i^* N_d)`, and Serre Duality -/

private theorem serre_duality (r : Nat) (E : P1Bundle r) :
    bundleH1 E = bundleH0 (bundleTwist (bundleDual E) (-2)) := by
  unfold bundleH1 bundleH0 bundleTwist bundleDual
  dsimp only
  congr 1
  funext j
  unfold lineH1 lineH0
  congr 1
  ring

private theorem part3_proof : Part3 := by
  refine ⟨serre_duality, ?_, ?_⟩
  · intro g p d E hE
    have hd := pencil_detDeg g p d E hE
    unfold detLineBundle
    rw [bundleH0_lineBundle, bundleH1_lineBundle, hd]
    constructor
    · intro hge
      unfold lineH0 lineH1 posPart
      have hp : 0 ≤ d - ((g : Int) + (p : Int)) + 1 := by omega
      have hn : ¬ (0 ≤ -(d - ((g : Int) + (p : Int))) - 1) := by omega
      rw [if_pos hp, if_neg hn]
      omega
    · intro hlt
      unfold lineH0 lineH1 posPart
      have hp : 0 ≤ -(d - ((g : Int) + (p : Int))) - 1 := by omega
      rw [if_pos hp]
      if hz : 0 ≤ d - ((g : Int) + (p : Int)) + 1 then
        rw [if_pos hz]
        omega
      else
        rw [if_neg hz]
        omega
  · intro g p d E hE
    have hd := pencil_detDeg g p d E hE
    unfold detLineBundle
    rw [bundleH0_lineBundle, detDeg_lineBundle, hd]
    refine ⟨?_, ?_, ?_⟩
    · unfold lineH0 posPart
      if h : 0 ≤ d - ((g : Int) + (p : Int)) + 1 then
        rw [if_pos h]
        omega
      else
        rw [if_neg h]
        omega
    · omega
    · omega

/-! ## Part 4: Splitting Positivity, Regularity, and Unique Splittings -/

private theorem bundleH1_eq_zero_iff (r : Nat) (E : P1Bundle r) :
    bundleH1 E = 0 ↔ ∀ j : Fin r, -1 ≤ E.splits j := by
  unfold bundleH1
  constructor
  · intro h0 j
    have hnn : ∀ i : Fin r, 0 ≤ lineH1 (E.splits i) := fun i => posPart_nonneg _
    have hj0 : lineH1 (E.splits j) = 0 := finIntSum_eq_zero_of_nonneg r _ hnn h0 j
    exact (lineH1_eq_zero_iff (E.splits j)).mp hj0
  · intro hall
    have hfun : (fun j : Fin r => lineH1 (E.splits j)) = (fun _ => 0) := by
      funext j
      exact (lineH1_eq_zero_iff (E.splits j)).mpr (hall j)
    rw [hfun, finIntSum_const]
    ring

private theorem part4_proof : Part4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r E
    refine ⟨bundleH1_eq_zero_iff r E, ?_⟩
    rw [bundleH1_eq_zero_iff]
    unfold bundleTwist
    dsimp only
    constructor
    · intro h j; have := h j; omega
    · intro h j; have := h j; omega
  · intro r E hreg
    have hall : ∀ j : Fin r, 0 ≤ E.splits j := by
      rw [bundleH1_eq_zero_iff] at hreg
      unfold bundleTwist at hreg
      dsimp only at hreg
      intro j
      have := hreg j
      omega
    have hdet_nn : 0 ≤ detDeg E := finIntSum_nonneg r E.splits hall
    have hh1 : bundleH1 E = 0 :=
      (bundleH1_eq_zero_iff r E).mpr (fun j => by have := hall j; omega)
    have hrr := bg_riemann_roch r E
    unfold bundleChi at hrr
    omega
  · intro g E hE hs0
    have hd := pencil_detDeg g 1 0 E hE
    unfold detDeg at hd
    simp only [finIntSum] at hd
    omega
  · intro p E hh0 hh1
    have hge : ∀ j : Fin (p + 1), -1 ≤ E.splits j :=
      (bundleH1_eq_zero_iff (p + 1) E).mp hh1
    have hf_nn : ∀ j : Fin (p + 1), 0 ≤ E.splits j + 1 := fun j => by
      have := hge j; omega
    have hsum1 : finIntSum (p + 1) (fun j => E.splits j + 1) = 1 := by
      have hfun : (fun j => E.splits j + 1) = (fun j => lineH0 (E.splits j)) := by
        funext j
        exact (lineH0_of_ge_neg1 (hge j)).symm
      rw [hfun]
      exact hh0
    rcases finIntSum_nonneg_eq_one (p + 1) (fun j => E.splits j + 1) hf_nn hsum1 with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    intro j
    have hj := hi j
    if heq : j = i then
      rw [if_pos heq] at hj ⊢
      omega
    else
      rw [if_neg heq] at hj ⊢
      omega

end OMA.S_mo_358259

theorem OMA.solution : type_of% @OMA.S_mo_358259.main :=
  ⟨OMA.S_mo_358259.part1_proof, OMA.S_mo_358259.part2_proof,
   OMA.S_mo_358259.part3_proof, OMA.S_mo_358259.part4_proof⟩
