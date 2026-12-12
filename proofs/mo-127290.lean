import OMAStatements.S_mo_127290
import Mathlib

open OMA.S_mo_127290
open scoped BigOperators Topology
open Filter

namespace OMA.P_mo_127290

lemma ns (n : ℕ) (f : Fin n → ℕ) : natSum n f = ∑ i, f i := by
  induction n with
  | zero => simp [natSum]
  | succ n ih => rw [natSum, ih, Fin.sum_univ_castSucc]; rfl

lemma zs (n : ℕ) (f : Fin n → ℤ) : intSum n f = ∑ i, f i := by
  induction n with
  | zero => simp [intSum]
  | succ n ih => rw [intSum, ih, Fin.sum_univ_castSucc]; rfl

lemma degree (C : StableNodalCurve) (i : Fin C.r) : 1 ≤ dualizingDeg C i := by
  have h := C.stable i
  unfold dualizingDeg
  omega

lemma genus (C : StableNodalCurve) :
    intSum C.r (dualizingDeg C) = 2 * arithGenus C - 2 := by
  have h : (∑ i : Fin C.r, (branchDeg C.src C.dst i : ℤ)) = 2 * C.δ := by
    simp only [branchDeg, ns, Nat.cast_sum, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [Finset.sum_comm]
    simp [Finset.sum_add_distrib, Finset.sum_ite_eq', mul_comm]
  simp only [zs, arithGenus, ns, Nat.cast_sum, dualizingDeg, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [h]
  ring

lemma escape (C : StableNodalCurve) (a : Fin C.δ → Bool) (i : Fin C.r)
    (hd : dualizingDeg C i = 1)
    (ha : ∀ e, (C.src e = i ↔ C.dst e = i) ∨ a e = true) :
    ∃ j, j ≠ i ∧ DualAdj C.src C.dst a i j := by
  classical
  by_contra! h
  have hh (e : Fin C.δ) : C.src e = i ↔ C.dst e = i := by
    rcases ha e with he | he
    · exact he
    · constructor
      · intro hs
        by_contra hn
        exact h _ hn ⟨e, he, Or.inl ⟨hs, rfl⟩⟩
      · intro ht
        by_contra hn
        exact h _ hn ⟨e, he, Or.inr ⟨rfl, ht⟩⟩
  have hb : branchDeg C.src C.dst i = 2 * ∑ e : Fin C.δ, (if C.dst e = i then 1 else 0) := by
    unfold branchDeg
    rw [ns]
    simp_rw [hh]
    rw [Finset.sum_add_distrib]
    omega
  unfold dualizingDeg at hd
  omega

lemma negV (C : StableNodalCurve) (a : Fin C.δ → Bool) (d : Fin C.r → ℤ)
    (h : ∀ i, d i < 0) : VanishesGlobally C a d :=
  fun _ hs i => hs.1 i (h i)

lemma pairV (C : StableNodalCurve) (a : Fin C.δ → Bool) (n : ℤ) (hn : 3 ≤ n)
    (p q : Fin C.r)
    (ha : p = q → ∀ e, (C.src e = p ↔ C.dst e = p) ∨ a e = true) :
    VanishesGlobally C a
      (fun i => (1-n)*dualizingDeg C i + (if i=p then 1 else 0) + (if i=q then 1 else 0)) := by
  intro s hs i
  have hd (j : Fin C.r) : (n-1)*dualizingDeg C j ≥ 2 := by
    nlinarith [degree C j, mul_nonneg (show 0 ≤ n-3 by omega) (show 0 ≤ dualizingDeg C j-1 by
      have := degree C j; omega)]
  by_cases hp : i = p <;> by_cases hq : i = q
  · by_cases hz : (1-n)*dualizingDeg C i + 1 + 1 < 0
    · exact hs.1 i (by simpa only [if_pos hp, if_pos hq] using hz)
    have hi : dualizingDeg C i = 1 := by
      nlinarith [hd i, degree C i, mul_nonneg (show 0 ≤ n-3 by omega)
        (show 0 ≤ dualizingDeg C i-1 by have := degree C i; omega)]
    obtain ⟨j, hj, he⟩ := escape C a i hi (by simpa [← hp] using ha (hp.symm.trans hq))
    refine hs.2 i j ?_ he ?_
    · simp only [if_pos hp, if_pos hq]; nlinarith [hd i]
    · apply hs.1 j
      simp only [if_neg (hp ▸ hj), if_neg (hq ▸ hj)]
      nlinarith [hd j]
  all_goals
    apply hs.1 i
    dsimp only
    split <;> (try split) <;> (try contradiction) <;> nlinarith [hd i]

lemma first : Part1 := by
  intro C
  have hpos : 0 < intSum C.r (dualizingDeg C) := by
    rw [zs]
    exact Finset.sum_pos (fun i _ => lt_of_lt_of_le (by decide) (degree C i))
      ⟨⟨0, C.hr⟩, Finset.mem_univ _⟩
  refine ⟨⟨by have := genus C; omega, genus C⟩, ?_, ?_⟩
  · intro n hn
    apply negV
    intro i
    exact mul_neg_of_neg_of_pos (by omega) (by have := degree C i; omega)
  · intro n hn
    have h (i : Fin C.r) : (1-n)*dualizingDeg C i ≤ -2 := by
      nlinarith [degree C i, mul_nonneg (show 0 ≤ n-3 by omega)
        (show 0 ≤ dualizingDeg C i-1 by have := degree C i; omega)]
    refine ⟨fun p q => pairV C _ n hn p q (by simp), ?_, ?_, ?_, ?_⟩
    · intro p
      have hh := pairV C (fun _ => true) n hn p p (by simp)
      convert hh using 2
      split <;> simp_all <;> ring
    · intro p e
      apply negV
      intro i
      split <;> linarith [h i]
    · intro e1 e2 _
      exact negV C _ _ fun i => by linarith [h i]
    · intro e
      apply pairV C _ n hn
      intro he j
      by_cases hj : j = e
      · left
        subst j
        simp [he]
      · right
        simp [hj]

def spike (c : ℚ) (n : ℕ) : ℚ := if n = 1 then c else 0

def shift (f : FPS) : FPS
  | 0 => 0
  | n+1 => f n

lemma shift_mul (f : FPS) (h0 : f 0 = 0) (h1 : f 1 = 0) : fpsMul (spike 1) (shift (fun n => f (n+2))) = f := by
  funext n
  match n with
  | 0 => simp [fpsMul, spike, shift, h0]
  | 1 => simp [fpsMul, spike, shift, h1]
  | k+2 =>
    change fpsMul.loop (spike 1) (shift (fun n => f (n+2))) k (k+2) = f (k+2)
    have hl (m : ℕ) : fpsMul.loop (spike 1) (shift (fun n => f (n+2))) k (m+1) = f (k+2) := by
      induction m with
      | zero => simp [fpsMul.loop, spike, shift, Nat.add_assoc]
      | succ m ih =>
        have hh : m+1+1 ≠ 1 := by omega
        rw [fpsMul.loop]
        simp only [spike, hh, if_false, zero_mul, add_zero, ih]
    exact hl (k+1)

lemma second : Part2 := by
  have hsq (u : NormNodeAlg) :
      InNodeMaxSq u ↔ (u.1 0 = 0 ∧ u.1 1 = 0 ∧ u.2 0 = 0 ∧ u.2 1 = 0) := by
    constructor
    · rintro ⟨a,b,c,d,⟨ha,ha'⟩,⟨hb,hb'⟩,⟨hc,hc'⟩,⟨hd,hd'⟩,rfl⟩
      simp [normAdd, normMul, fpsAdd, fpsMul, ha, ha', hb, hb', hc, hc', hd, hd']
    · rintro ⟨a,b,c,d⟩
      refine ⟨(spike 1,spike 1), (shift fun n => u.1 (n+2),shift fun n => u.2 (n+2)),
        (0,0), (0,0), ?_, ?_, ?_, ?_, ?_⟩ <;>
        try simp [InNodeMax, spike, shift]
      have hz : fpsMul 0 0 = 0 := by
        funext n
        match n with
        | 0 => simp [fpsMul]
        | 1 => simp [fpsMul]
        | k+2 =>
          change fpsMul.loop 0 0 k (k+2) = 0
          have hh (m : ℕ) : fpsMul.loop 0 0 k m = 0 := by
            induction m with
            | zero => simp [fpsMul.loop]
            | succ m ih => simp [fpsMul.loop, ih]
          exact hh _
      have hadd (f : FPS) : fpsAdd f 0 = f := by
        funext n
        exact add_zero (f n)
      simp [normAdd, normMul, shift_mul _ a b, shift_mul _ c d, hz, hadd]
  refine ⟨?_, hsq, fun c d => ⟨(spike c,spike d), by simp [InNodeMax, spike]⟩, ?_⟩
  · intro u
    constructor
    · intro h
      exact ⟨by simpa [InNodeRing, normMul, fpsMul] using h (fun _ => 1, fun _ => 0),
        by simpa [InNodeRing, normMul, fpsMul] using (h (fun _ => 0, fun _ => 1)).symm⟩
    · rintro ⟨h,k⟩ v
      simp [InNodeRing, normMul, fpsMul, h, k]
  · rintro u ⟨h,k⟩
    simp [hsq, h, k]

lemma denom (t : ℚ) (h : t ≠ 1) (k : t ≠ -1) : t^2-1 ≠ 0 := by
  intro he
  have hm : (t-1)*(t+1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hm with hm | hm <;> (first | exact h (by linarith) | exact k (by linarith))

lemma phi2eq (t : ℚ) (h : t ≠ 0) (h1 : t ≠ 1) (h2 : t ≠ -1) :
    ProjEq (phi2Smooth t) (phi2Smooth (-1/t)) := by
  have hd := denom t h1 h2
  have hd' : 1-t^2 ≠ 0 := by intro hz; apply hd; linarith
  have hrewrite : (-1/t)^2-1 = (1-t^2)/t^2 := by field_simp [h] <;> ring
  have hr : 2*t/(t^2-1) = 2*(-1/t)/((-1/t)^2-1) := by
    rw [hrewrite]
    field_simp [h, hd, hd'] <;> ring
  have hs (x : ℚ) : 4*x^2/(x^2-1)^2 = (2*x/(x^2-1))^2 := by rw [div_pow]; ring
  refine ⟨1, one_ne_zero, fun i => ?_⟩
  fin_cases i
  · norm_num [phi2Smooth]
  · change 2*t/(t^2-1) = 1*(2*(-1/t)/((-1/t)^2-1))
    simpa only [one_mul] using hr
  · change 4*t^2/(t^2-1)^2 = 1*(4*(-1/t)^2/((-1/t)^2-1)^2)
    rw [one_mul, hs, hs, hr]

lemma nonzero {f : ℚ → ℚ} (h : ContinuousAt f 0) (hf : f 0 ≠ 0) :
    ∀ᶠ u in 𝓝 (0 : ℚ), f u ≠ 0 := h.eventually_ne hf

lemma tangent (f : ℚ → ℚ) (v : ℚ) (r : ℚ → ℚ) (hc : ContinuousAt r 0)
    (h : ∀ᶠ u in 𝓝 (0 : ℚ), u ≠ 0 → f u - v*u = u^2*r u) :
    HasBranchTangent f v := by
  let B := |r 0| + 1
  have hB : -B < r 0 ∧ r 0 < B := by
    dsimp [B]
    constructor <;> linarith [le_abs_self (r 0), neg_abs_le (r 0)]
  have hr : ∀ᶠ u in 𝓝 (0 : ℚ), r u ∈ Set.Ioo (-B) B :=
    hc (Ioo_mem_nhds hB.1 hB.2)
  obtain ⟨l,k,hk,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h.and hr)
  have hl : l < 0 := hk.1
  have hk' : 0 < k := hk.2
  refine ⟨min (-l) k, B^2, lt_min (by linarith) hk', sq_nonneg B, ?_⟩
  intro u hu hul huk
  have hh := hsub (show u ∈ Set.Ioo l k from
    ⟨by linarith [min_le_left (-l) k], lt_of_lt_of_le huk (min_le_right (-l) k)⟩)
  obtain ⟨he, hb⟩ := hh
  rw [he hu]
  have hab : |r u| ≤ B := (abs_le.mpr ⟨hb.1.le, hb.2.le⟩)
  have hs : r u ^ 2 ≤ B^2 := by
    have := mul_self_le_mul_self (abs_nonneg (r u)) hab
    simpa only [← sq, sq_abs] using this
  calc
    (u^2 * r u)^2 = u^4 * (r u)^2 := by ring
    _ ≤ u^4 * B^2 := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

lemma smooth (t : ℚ) (h1 : t ≠ 1) (h2 : t ≠ -1) :
    ∃ v : ℚ, v ≠ 0 ∧ HasBranchTangent (fun u => phi3Smooth (t+u) 1 - phi3Smooth t 1) v := by
  have hd := denom t h1 h2
  refine ⟨-2*(t^2+1)/(t^2-1)^2, div_ne_zero (by nlinarith [sq_nonneg t]) (pow_ne_zero _ hd), ?_⟩
  apply tangent _ _ (fun u => 2*(t^3+t^2*u+3*t+u)/((t^2-1)^2*((t+u)^2-1)))
  · fun_prop (disch := simp [hd])
  · filter_upwards [nonzero (f := fun u => (t+u)^2-1) (by fun_prop) (by simpa using hd)] with u hu _
    change 2*(t+u)/((t+u)^2-1) - 2*t/(t^2-1) - _ = _
    field_simp [hd, hu]
    <;> ring

lemma nodeA : HasBranchTangent (fun u => phi3Smooth u 1) (-2) := by
  apply tangent _ _ (fun u => 2*u/(u^2-1))
  · fun_prop (disch := norm_num)
  · filter_upwards [nonzero (f := fun u => u^2-1) (by fun_prop) (by norm_num)] with u hu _
    change 2*u/(u^2-1) - (-2)*u = _
    field_simp [hu]
    <;> ring

lemma nodeB : HasBranchTangent (fun u => phi3Smooth u 4) 1 ∧
    HasBranchTangent (fun u => phi3Smooth (1/u) 4) 1 := by
  constructor <;> apply tangent _ _ (fun u => u*(3-u^2)/(u^2-1)^2)
  all_goals try solve | fun_prop (disch := norm_num)
  · filter_upwards [nonzero (f := fun u => u^2-1) (by fun_prop) (by norm_num)] with u hu _
    change u*(u^2+1)/(u^2-1)^2 - 1*u = _
    field_simp [hu] <;> ring
  · filter_upwards [nonzero (f := fun u => u^2-1) (by fun_prop) (by norm_num)] with u hu hn
    have hu' : 1-u^2 ≠ 0 := by intro hz; apply hu; linarith
    change (1/u)*((1/u)^2+1)/((1/u)^2-1)^2 - 1*u = _
    rw [show (1/u)^2-1 = (1-u^2)/u^2 by field_simp [hn] <;> ring]
    field_simp [hu, hu', hn] <;> ring

lemma nodeC : HasBranchTangent (fun u => phi3Smooth (1/u) 1) 2 := by
  apply tangent _ _ (fun u => -2*u/(u^2-1))
  · fun_prop (disch := norm_num)
  · filter_upwards [nonzero (f := fun u => u^2-1) (by fun_prop) (by norm_num)] with u hu hn
    change 2*(1/u)/((1/u)^2-1) - 2*u = _
    have hu' : 1-u^2 ≠ 0 := by intro hz; apply hu; linarith
    rw [show (1/u)^2-1 = (1-u^2)/u^2 by field_simp [hn] <;> ring]
    field_simp [hu, hu', hn] <;> ring

lemma nodeD (a : ℚ) (ha : a^2 = 1) :
    HasBranchTangent (fun u => phi3Smooth (a+u) 2 / phi3Smooth (a+u) 3) 1 ∧
    HasBranchTangent (fun u => phi3Smooth (a+u) 4 / phi3Smooth (a+u) 3) (a/2) := by
  have ha0 : a ≠ 0 := by intro hz; simp [hz] at ha
  have h := nonzero (f := fun u => a+u) (by fun_prop) (by simpa using ha0)
  have h' := nonzero (f := fun u => 2*a+u) (by fun_prop) (by simp [ha0])
  constructor
  · apply tangent _ _ (fun u => -1/(2*(a+u)))
    · fun_prop (disch := simp [ha0])
    · filter_upwards [h,h'] with u hu hv hn
      have hd : (a+u)^2-1 ≠ 0 := by
        rw [show (a+u)^2-1 = u*(2*a+u) by nlinarith]
        exact mul_ne_zero hn hv
      change (4*(a+u)^2/((a+u)^2-1)^2)/(8*(a+u)^3/((a+u)^2-1)^3) - 1*u = _
      rw [show (4*(a+u)^2/((a+u)^2-1)^2)/(8*(a+u)^3/((a+u)^2-1)^3) =
        ((a+u)^2-1)/(2*(a+u)) by field_simp [hu,hd] <;> ring]
      field_simp [hu]
      linear_combination ha
  · apply tangent _ _ (fun u => (u^2-2)/(8*(a+u)^2))
    · fun_prop (disch := simp [ha0])
    · filter_upwards [h,h'] with u hu hv hn
      have hd : (a+u)^2-1 ≠ 0 := by
        rw [show (a+u)^2-1 = u*(2*a+u) by nlinarith]
        exact mul_ne_zero hn hv
      change ((a+u)*((a+u)^2+1)/((a+u)^2-1)^2)/(8*(a+u)^3/((a+u)^2-1)^3) - (a/2)*u = _
      rw [show ((a+u)*((a+u)^2+1)/((a+u)^2-1)^2)/(8*(a+u)^3/((a+u)^2-1)^3) =
        (((a+u)^2+1)*((a+u)^2-1))/(8*(a+u)^2) by field_simp [hu,hd] <;> ring]
      field_simp [hu]
      linear_combination (2*(a^2+1)-4*u^2)*ha

lemma third : Part3 := by
  refine ⟨phi2eq, ⟨2,-1/2,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,
    by norm_num,by norm_num,phi2eq 2 (by norm_num) (by norm_num) (by norm_num)⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x y hx hx1 hx2 hy hy1 hy2 ⟨c,_,hc⟩
    have hc1 : c = 1 := by simpa [phi3Smooth] using (hc 0).symm
    have hA : 2*x/(x^2-1) = 2*y/(y^2-1) := by simpa [phi3Smooth, hc1] using hc 1
    have hB : x*(x^2+1)/(x^2-1)^2 = y*(y^2+1)/(y^2-1)^2 := by
      simpa [phi3Smooth, hc1] using hc 4
    have hd := denom x hx1 hx2
    have he := denom y hy1 hy2
    have hR : (x^2+1)/(x^2-1) = (y^2+1)/(y^2-1) := by
      apply mul_left_cancel₀ (div_ne_zero (mul_ne_zero (show (2 : ℚ) ≠ 0 by norm_num) hx) hd)
      conv_rhs => rw [hA]
      calc
        _ = 2*(x*(x^2+1)/(x^2-1)^2) := by field_simp [hd] <;> ring
        _ = 2*(y*(y^2+1)/(y^2-1)^2) := by rw [hB]
        _ = _ := by field_simp [he] <;> ring
    have hxy : x^2 = y^2 := by field_simp [hd,he] at hR; nlinarith
    rw [← hxy] at hA
    field_simp [hd] at hA
    linarith
  · intro t ht h1 h2
    constructor <;> rintro ⟨c,_,hc⟩
    · exact div_ne_zero (mul_ne_zero (show (2 : ℚ) ≠ 0 by norm_num) ht) (denom t h1 h2)
        (by simpa [phi3Smooth, phi3Node1] using hc 1)
    · simpa [phi3Smooth, phi3Node2] using hc 0
  · rintro ⟨c,_,hc⟩
    have hz : (1 : ℚ) = c * 0 := hc 0
    norm_num at hz
  · exact fun t _ => smooth t
  · exact ⟨-2,1,2,1,nodeA,nodeB.1,nodeC,nodeB.2,by norm_num⟩
  · have h := nodeD 1 (by norm_num)
    have k := nodeD (-1) (by norm_num)
    exact ⟨1,1/2,1,(-1)/2,h.1,h.2,k.1,k.2,by norm_num⟩

end OMA.P_mo_127290

theorem OMA.solution : type_of% @OMA.S_mo_127290.main :=
  ⟨OMA.P_mo_127290.first, OMA.P_mo_127290.second, OMA.P_mo_127290.third⟩
