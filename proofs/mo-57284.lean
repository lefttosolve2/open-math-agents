import OMAStatements.S_mo_57284

open OMA.S_mo_57284 MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

namespace InventoryQuote

private theorem moments {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (η ξ : Ω → ℝ) (q : Quote) (μ v x p : ℝ)
    (hη : MemLp η 2 P) (hξ : MemLp ξ 2 P) (hi : η ⟂ᵢ[P] ξ)
    (hmeanη : (∫ ω, η ω ∂P) = 0) (hmeanξ : (∫ ω, ξ ω ∂P) = 0) :
    let Y := fun ω => value q (v+η ω) (x+μ*(v-p)+ξ ω)
    (∫ ω, Y ω ∂P) = meanNext μ q v x p ∧
    Var[Y; P] = varianceNext (Var[η; P]) (Var[ξ; P]) q := by
  let M := meanNext μ q v x p
  let η' (ω : Ω) := q.fundamental * η ω
  let ξ' (ω : Ω) := q.inventory * ξ ω
  have hη' : MemLp η' 2 P := hη.const_mul _
  have hξ' : MemLp ξ' 2 P := hξ.const_mul _
  have intη := hη'.integrable (by norm_num)
  have intξ := hξ'.integrable (by norm_num)
  have hY : (fun ω => value q (v+η ω) (x+μ*(v-p)+ξ ω)) =
      (fun ω => M+(η' ω+ξ' ω)) := by
    funext ω
    dsimp [M, meanNext, value, η', ξ']
    ring
  simp only [hY]
  constructor
  · have he : (∫ ω, M+(η' ω+ξ' ω) ∂P) =
        (∫ _ : Ω, M ∂P) + ∫ ω, η' ω+ξ' ω ∂P := by
      simpa only [Pi.add_apply] using integral_add (integrable_const M) (intη.add intξ)
    rw [he, integral_add intη intξ, integral_const]
    simp [η', ξ', integral_const_mul, hmeanη, hmeanξ, M]
  · have hv : Var[fun ω => M+(η' ω+ξ' ω); P] = Var[η'+ξ'; P] := by
      simpa only [Pi.add_apply] using variance_const_add (hη'.add hξ').aestronglyMeasurable M
    rw [hv, variance_add hη' hξ']
    dsimp [η', ξ']
    rw [variance_const_mul, variance_const_mul, covariance_const_mul_left,
      covariance_const_mul_right, hi.covariance_eq_zero hη hξ]
    simp [varianceNext]

private theorem original_factor (δ μ risk interest vv vx : ℝ) (next : Quote) (v x p : ℝ) :
    original δ μ risk interest vv vx next v x p ↔
    x * (p-(δ*(interest+meanNext μ next v x p)+risk*x*varianceNext vv vx next)) = 0 := by
  unfold original
  rw [show x*(p-δ*(interest+meanNext μ next v x p))-risk*x^2*varianceNext vv vx next =
    x*(p-(δ*(interest+meanNext μ next v x p)+risk*x*varianceNext vv vx next)) by ring]

private theorem original_reduced (δ μ risk interest vv vx : ℝ) (next : Quote)
    (v x p : ℝ) (hx : x ≠ 0) :
    original δ μ risk interest vv vx next v x p ↔
      reduced δ μ risk interest vv vx next v x p := by
  rw [original_factor, mul_eq_zero, or_iff_right hx, sub_eq_zero]
  rfl

private theorem backward_step (δ μ risk interest vv vx : ℝ) (next : Quote)
    (hd : 0 ≤ δ) (hμ : 0 ≤ μ) (hr : 0 ≤ risk) (hvv : 0 ≤ vv) (hvx : 0 ≤ vx)
    (hi : 0 ≤ next.inventory) :
    0 ≤ (backward δ μ risk interest vv vx next).inventory ∧
    ∀ v x p,
      (reduced δ μ risk interest vv vx next v x p ↔
        p = value (backward δ μ risk interest vv vx next) v x) ∧
      (x ≠ 0 →
        (original δ μ risk interest vv vx next v x p ↔
          p = value (backward δ μ risk interest vv vx next) v x)) := by
  let D := 1+δ*μ*next.inventory
  have hD : 0 < D := by dsimp [D]; positivity
  have hvar : 0 ≤ varianceNext vv vx next := by unfold varianceNext; positivity
  refine ⟨div_nonneg (by positivity) hD.le, ?_⟩
  intro v x p
  let N := δ*(interest+next.intercept)+δ*(next.fundamental+μ*next.inventory)*v
    +(δ*next.inventory+risk*varianceNext vv vx next)*x
  have hrow : reduced δ μ risk interest vv vx next v x p ↔ D*p=N := by
    unfold reduced meanNext value
    dsimp [D,N]
    constructor <;> intro h <;> nlinarith only [h]
  have hval : value (backward δ μ risk interest vv vx next) v x = N/D := by
    dsimp [backward,value,N,D]
    ring
  have hsolve : reduced δ μ risk interest vv vx next v x p ↔
      p = value (backward δ μ risk interest vv vx next) v x := by
    rw [hval, eq_div_iff hD.ne', mul_comm p D]
    exact hrow
  exact ⟨hsolve, fun hx => (original_reduced _ _ _ _ _ _ _ _ _ _ hx).trans hsolve⟩

private theorem coefficient_gap (δ μ risk interest vv vx : ℝ) (q : Quote) (v x : ℝ) :
    value q v x -
      (δ*(interest+meanNext μ q v x (value q v x))+risk*x*varianceNext vv vx q) =
    (denominator δ μ q*q.intercept-δ*interest) +
      (denominator δ μ q*q.fundamental-δ*μ*q.inventory)*v +
      (denominator δ μ q*q.inventory-risk*varianceNext vv vx q)*x := by
  unfold meanNext value denominator
  ring

private theorem stationary_coefficients (δ μ risk interest vv vx : ℝ) (q : Quote) :
    equilibrium δ μ risk interest vv vx q ↔ affineFixed δ μ risk interest vv vx q := by
  constructor
  · intro h
    have eq (v x : ℝ) (hx : x ≠ 0) :
        (denominator δ μ q*q.intercept-δ*interest) +
          (denominator δ μ q*q.fundamental-δ*μ*q.inventory)*v +
          (denominator δ μ q*q.inventory-risk*varianceNext vv vx q)*x=0 := by
      have hh := (original_reduced _ _ _ _ _ _ _ _ _ _ hx).1 (h v x)
      rw [← coefficient_gap, sub_eq_zero]
      exact hh
    have e1 := eq 0 1 (by norm_num)
    have e2 := eq 0 2 (by norm_num)
    have e3 := eq 1 1 (by norm_num)
    exact ⟨by linarith only [e1,e2], by linarith only [e1,e3], by linarith only [e1,e2]⟩
  · rintro ⟨ha,hb,hc⟩ v x
    rw [original_factor, coefficient_gap, ha, hb, hc]
    ring

private theorem constant_and_loading (δ μ risk interest vv vx : ℝ) (hδ : δ < 1) :
    equilibrium δ μ risk interest vv vx ⟨δ*interest/(1-δ),0,0⟩ ∧
    ∀ q, equilibrium δ μ risk interest vv vx q → q.fundamental ≠ 1 := by
  constructor
  · rw [stationary_coefficients]
    refine ⟨?_, ?_, ?_⟩
    · simp only [denominator, mul_zero, add_zero]
      field_simp [ne_of_gt (sub_pos.mpr hδ)]
    · simp [denominator]
    · simp [varianceNext]
  · intro q h hB
    have hb := ((stationary_coefficients _ _ _ _ _ _ _).mp h).2.1
    rw [hB] at hb
    unfold denominator at hb
    linarith

private theorem scaled_equilibrium (δ μ risk interest vv vx y : ℝ)
    (hd₀ : 0 < δ) (hd₁ : δ < 1) (hμ : 0 < μ) (hy : 0 < y) :
    equilibrium δ μ risk interest vv vx (scaledQuote δ μ interest y) ↔
      cubic (α δ μ risk vx) (β δ μ risk vv) y := by
  let t := 1-δ
  let l := δ*μ
  let q := scaledQuote δ μ interest y
  have ht : 0 < t := sub_pos.mpr hd₁
  have hl : 0 < l := mul_pos hd₀ hμ
  have hy1 : 0 < 1+y := by linarith
  change equilibrium δ μ risk interest vv vx q ↔ _
  have hqA : q.intercept = δ*interest/(t*(1+y)) := rfl
  have hqB : q.fundamental = y/(1+y) := rfl
  have hqC : q.inventory = t*y/l := rfl
  have hden : denominator δ μ q = t*(1+y) := by
    change t+l*q.inventory=t*(1+y)
    rw [hqC]
    field_simp [hl.ne']
  have hA : denominator δ μ q*q.intercept=δ*interest := by
    rw [hden,hqA]
    field_simp [ht.ne',hy1.ne']
  have hB : denominator δ μ q*q.fundamental=δ*μ*q.inventory := by
    change denominator δ μ q*q.fundamental=l*q.inventory
    rw [hden,hqB,hqC]
    field_simp [hl.ne',hy1.ne']
  have hid :
      denominator δ μ q*q.inventory-risk*varianceNext vv vx q =
      t^2*y/(l*(1+y)^2) *
        ((1+α δ μ risk vx*y)*(1+y)^2-β δ μ risk vv*y) := by
    unfold varianceNext
    rw [hden,hqB,hqC]
    change t*(1+y)*(t*y/l)-risk*((y/(1+y))^2*vv+(t*y/l)^2*vx) =
      t^2*y/(l*(1+y)^2) * ((1+(1-risk*vx/l)*y)*(1+y)^2-(risk*vv*l/t^2)*y)
    field_simp [ht.ne',hl.ne',hy1.ne']
    ring
  have hfactor : t^2*y/(l*(1+y)^2) ≠ 0 := by positivity
  rw [stationary_coefficients]
  constructor
  · intro h
    have hc := sub_eq_zero.mpr h.2.2
    rw [hid, mul_eq_zero, or_iff_right hfactor, sub_eq_zero] at hc
    exact hc
  · intro hc
    refine ⟨hA,hB,sub_eq_zero.mp ?_⟩
    rw [hid, show (1+α δ μ risk vx*y)*(1+y)^2 = β δ μ risk vv*y from hc, sub_self, mul_zero]

private theorem normalized (δ μ risk interest vv vx : ℝ) (hd₀ : 0 < δ) (hd₁ : δ < 1)
    (hμ : 0 < μ) (q : Quote) (hC : 0 < q.inventory) :
    equilibrium δ μ risk interest vv vx q ↔
      ∃ y, 0 < y ∧ q = scaledQuote δ μ interest y ∧
        cubic (α δ μ risk vx) (β δ μ risk vv) y := by
  constructor
  · intro hq
    let t := 1-δ
    let l := δ*μ
    let y := l*q.inventory/t
    have ht : 0 < t := sub_pos.mpr hd₁
    have hl : 0 < l := mul_pos hd₀ hμ
    have hy : 0 < y := div_pos (mul_pos hl hC) ht
    have hy1 : 0 < 1+y := by linarith
    have hprod : l*q.inventory=t*y := by
      dsimp [y]
      field_simp [ht.ne']
    have hden : denominator δ μ q = t*(1+y) := by
      change t+l*q.inventory=t*(1+y)
      rw [hprod]
      ring
    obtain ⟨hA,hB,_⟩ := (stationary_coefficients _ _ _ _ _ _ _).1 hq
    have hqa : q.intercept=δ*interest/(t*(1+y)) := by
      apply (eq_div_iff (mul_pos ht hy1).ne').2
      rw [mul_comm, ← hden]
      exact hA
    have hqb : q.fundamental=y/(1+y) := by
      apply (eq_div_iff hy1.ne').2
      rw [hden, show δ*μ*q.inventory=l*q.inventory from rfl, hprod] at hB
      exact mul_left_cancel₀ ht.ne' (by rw [← hB]; ring)
    have hqc : q.inventory=t*y/l := by
      apply (eq_div_iff hl.ne').2
      rw [mul_comm, hprod]
    have hsame : q=scaledQuote δ μ interest y := by
      cases q
      congr
    refine ⟨y, hy, hsame, (scaled_equilibrium δ μ risk interest vv vx y hd₀ hd₁ hμ hy).1 ?_⟩
    rwa [hsame] at hq
  · rintro ⟨y,hy,rfl,hc⟩
    exact (scaled_equilibrium _ _ _ _ _ _ _ hd₀ hd₁ hμ hy).2 hc

private theorem cubic_form {b y : ℝ} : cubic 1 b y ↔ (1+y)^3=b*y := by
  unfold cubic
  rw [show (1+1*y)*(1+y)^2=(1+y)^3 by ring]

private theorem cubic_factor (y : ℝ) :
    4*(1+y)^3-27*y=(2*y-1)^2*(y+4) := by ring

private theorem cubic_lower {b y : ℝ} (hy : 0 < y) (hc : cubic 1 b y) : 27/4 ≤ b := by
  have h := cubic_form.1 hc
  have hfactor : 0 ≤ (2*y-1)^2*(y+4) := by positivity
  rw [← cubic_factor, h] at hfactor
  have hn : 0 ≤ (4*b-27)*y := by nlinarith only [hfactor]
  have := nonneg_of_mul_nonneg_left hn hy
  linarith

private theorem cubic_tangent (y : ℝ) (hy : 0 < y) :
    cubic 1 (27/4) y ↔ y=1/2 := by
  rw [cubic_form]
  constructor
  · intro he
    have h : (2*y-1)^2*(y+4)=0 := by rw [← cubic_factor, he]; ring
    have hs : (2*y-1)^2=0 := (mul_eq_zero.mp h).resolve_right (by positivity)
    have hlin : 2*y-1=0 := by simpa using hs
    linarith
  · rintro rfl
    norm_num

private theorem cubic_two (b : ℝ) (hb : 27/4 < b) :
    (∃ y, 0 < y ∧ y < 1/2 ∧ cubic 1 b y) ∧
    (∃ y, 1/2 < y ∧ cubic 1 b y) := by
  let f (y : ℝ) := (1+y)^3-b*y
  have hf : Continuous f := by dsimp [f]; fun_prop
  have h₀ : 0 < f 0 := by norm_num [f]
  have hmid : f (1/2) < 0 := by dsimp [f]; linarith
  have hex (y : ℝ) (hy : f y=0) : cubic 1 b y :=
    cubic_form.2 (sub_eq_zero.mp hy)
  constructor
  · have hm : (0 : ℝ) ∈ Icc (f (1/2)) (f 0) := ⟨hmid.le,h₀.le⟩
    obtain ⟨y,hy,he⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1/2)
      hf.continuousOn hm
    have hy0 : 0 < y := lt_of_le_of_ne hy.1 (fun h => (ne_of_gt h₀) (h ▸ he))
    have hym : y < 1/2 := lt_of_le_of_ne hy.2 (fun h => (ne_of_lt hmid) (h ▸ he))
    exact ⟨y,hy0,hym,hex y he⟩
  · let U := b+2
    have hU : 0 < U := by dsimp [U]; linarith
    have hUh : (1/2 : ℝ) ≤ U := by dsimp [U]; linarith
    have hbU : b ≤ U^2 := by
      have h := mul_le_mul_of_nonneg_left (show 1 ≤ U by dsimp [U]; linarith) hU.le
      dsimp [U] at *
      nlinarith only [h]
    have hpow : U^3 ≤ (1+U)^3 := pow_le_pow_left₀ hU.le (by linarith) 3
    have hU0 : 0 ≤ f U := by
      have h := mul_le_mul_of_nonneg_right hbU hU.le
      dsimp [f]
      nlinarith only [h,hpow]
    obtain ⟨y,hy,he⟩ := intermediate_value_Icc hUh hf.continuousOn (show 0 ∈ Icc (f (1/2)) (f U)
      from ⟨hmid.le,hU0⟩)
    have hym : 1/2 < y := lt_of_le_of_ne hy.1 (fun h => (ne_of_lt hmid) (h ▸ he))
    exact ⟨y,hym,hex y he⟩

private theorem cubic_threshold (b : ℝ) : (∃ y, 0<y ∧ cubic 1 b y) ↔ 27/4 ≤ b := by
  constructor
  · rintro ⟨y,hy,hc⟩
    exact cubic_lower hy hc
  · intro hb
    rcases lt_or_eq_of_le hb with hlt | heq
    · obtain ⟨y,hy,_,hc⟩ := (cubic_two b hlt).1
      exact ⟨y,hy,hc⟩
    · subst b
      exact ⟨1/2,by norm_num,(cubic_tangent _ (by norm_num)).2 rfl⟩

private theorem no_three_positive_roots (b u v w : ℝ)
    (hu : 0 < u) (huv : u < v) (hvw : v < w)
    (hcu : cubic 1 b u) (hcv : cubic 1 b v) (hcw : cubic 1 b w) : False := by
  have relation (s t : ℝ) (hs : cubic 1 b s) (ht : cubic 1 b t) (hne : s ≠ t) :
      s*t*(s+t+3)=1 := by
    have h₁ := cubic_form.1 hs
    have h₂ := cubic_form.1 ht
    have h : (s*t*(s+t+3)-1)*(s-t) = t*(1+s)^3-s*(1+t)^3 := by ring
    rw [h₁,h₂] at h
    have hz : (s*t*(s+t+3)-1)*(s-t)=0 := by
      rw [h]
      ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hne))
  have hv : 0 < v := hu.trans huv
  have hw : 0 < w := hv.trans hvw
  have h₁ : u*v*(u+v+3)=1 := relation u v hcu hcv huv.ne
  have h₂ : v*w*(v+w+3)=1 := relation v w hcv hcw hvw.ne
  have h₃ : u*v < v*w := by
    rw [mul_comm v w]
    exact mul_lt_mul_of_pos_right (huv.trans hvw) hv
  have h₄ : u+v+3 ≤ v+w+3 := by linarith
  have hlt : u*v*(u+v+3) < v*w*(v+w+3) :=
    (mul_lt_mul_of_pos_right h₃ (by positivity)).trans_le
      (mul_le_mul_of_nonneg_left h₄ (mul_nonneg hv.le hw.le))
  rw [h₁,h₂] at hlt
  exact lt_irrefl _ hlt

private theorem explicit_example (interest : ℝ) :
    equilibrium (1/2) 1 1 interest (18/7) (5/14) (scaledQuote (1/2) 1 interest (1/2)) ∧
    equilibrium (1/2) 1 1 interest (18/7) (5/14) (scaledQuote (1/2) 1 interest 1) ∧
    (scaledQuote (1/2) 1 interest (1/2)).inventory ≠
      (scaledQuote (1/2) 1 interest 1).inventory ∧
    |1-(scaledQuote (1/2) 1 interest (1/2)).inventory| < 1 ∧
    |1-(scaledQuote (1/2) 1 interest 1).inventory| < 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [scaled_equilibrium]
    all_goals norm_num [cubic,α,β]
  · rw [scaled_equilibrium]
    all_goals norm_num [cubic,α,β]
  · norm_num [scaledQuote]
  · norm_num [scaledQuote]
  · norm_num [scaledQuote]

end InventoryQuote

theorem OMA.solution : type_of% @OMA.S_mo_57284.main :=
  ⟨InventoryQuote.moments, InventoryQuote.backward_step, InventoryQuote.stationary_coefficients,
    InventoryQuote.constant_and_loading, InventoryQuote.normalized, InventoryQuote.cubic_threshold,
    InventoryQuote.cubic_tangent, InventoryQuote.cubic_two, InventoryQuote.no_three_positive_roots,
    InventoryQuote.explicit_example⟩
