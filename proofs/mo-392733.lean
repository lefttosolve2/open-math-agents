import OMAStatements.S_mo_392733
import Mathlib

/-!
# Maximal finite orthogonal groups

Use the shortest-element argument from the elementary proof of Jordan's
theorem. When this element is small, the sharp conclusion needed here is
commutation of all its conjugates. We convert a skew witness to an actual
finite extension via a spectral projection. Finally the grid gives both
a uniform order bound and a conjugacy certificate via averaging.
-/
open scoped Matrix.Norms.L2Operator MatrixOrder Pointwise
open OMA.S_mo_392733

namespace PointGroups

section Extension
open Subgroup
variable {A : Type} [Group A]

private lemma finite_closure (s : Set A) (h : s.Finite)
    (ht : ∀ x ∈ s, IsOfFinOrder x) (hc : ∀ x ∈ s, ∀ y ∈ s, Commute x y) :
    (closure s : Set A).Finite := by
  induction s, h using Set.Finite.induction_on with
  | empty => simp
  | @insert a s _ _ ih =>
    have hi := ih (fun x hx => ht x (Set.mem_insert_of_mem _ hx))
      (fun x hx y hy => hc x (Set.mem_insert_of_mem _ hx) y (Set.mem_insert_of_mem _ hy))
    have le : zpowers a ≤ centralizer (closure s : Set A) := by
      apply le_centralizer_iff.mpr
      apply (closure_le _).mpr
      intro y hy
      apply mem_centralizer_iff.mpr
      intro z hz
      exact ((zpowers_le.mpr (show a ∈ centralizer ({y} : Set A) from by
        rw [mem_centralizer_iff]
        simpa using (hc y (Set.mem_insert_of_mem _ hy) a (by simp)).eq)) hz
        |> mem_centralizer_iff.mp) y (by simp) |>.symm
    have norm := le.trans (centralizer_le_normalizer _)
    rw [show insert a s = s ∪ {a} by ext; simp, Subgroup.closure_union, ← zpowers_eq_closure,
      coe_mul_of_right_le_normalizer_left _ _ norm]
    exact hi.mul (ht a (by simp)).finite_zpowers

private lemma extension (G : Subgroup A) [Finite G] (b : A) (hb : IsOfFinOrder b)
    (hc : ∀ g ∈ G, Commute b (g*b*g⁻¹)) :
    ∃ H : Subgroup A, Finite H ∧ G ≤ H ∧ b ∈ H := by
  let s : Set A := Set.range fun g : G => g.val * b * g.val⁻¹
  have fin : (closure s : Set A).Finite := by
    apply finite_closure s (Set.finite_range _)
    · rintro _ ⟨g,rfl⟩
      obtain ⟨m,hm,he⟩ := isOfFinOrder_iff_pow_eq_one.mp hb
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,by rw [conj_pow,he]; simp⟩
    · rintro _ ⟨g,rfl⟩ _ ⟨k,rfl⟩
      have e := (hc (g.val⁻¹*k.val) (G.mul_mem (G.inv_mem g.property) k.property)).eq
      have t := congrArg (fun a => g.val * a * g.val⁻¹) e
      change _ * _ = _ * _
      convert t using 1 <;> group
  have norm : G ≤ normalizer (closure s : Set A) := by
    apply le_normalizer_closure_iff.mpr
    rintro g hg _ ⟨k,rfl⟩
    apply Subgroup.subset_closure
    refine ⟨⟨g*k.val,G.mul_mem hg k.property⟩,?_⟩
    change g*k.val*b*(g*k.val)⁻¹ = _
    group
  refine ⟨closure s ⊔ G,?_,le_sup_right,?_⟩
  · change Finite ↥(↑(closure s ⊔ G) : Set A)
    rw [Set.finite_coe_iff,coe_mul_of_right_le_normalizer_left _ _ norm]
    exact fin.mul (Set.finite_coe_iff.mp (inferInstance : Finite G))
  · apply (show closure s ≤ closure s ⊔ G from le_sup_left)
    exact Subgroup.subset_closure (show b ∈ s from ⟨1, by simp⟩)
end Extension

variable {d : ℕ}

/-- Select a rotation block from any nonzero skew-symmetric matrix, inside
its double commutant. The real spectrum of a finite matrix is finite, so the
indicator of one nonzero eigenvalue is continuous on that spectrum. -/
private lemma block (X : M d) (hx : star X = -X) (h0 : X ≠ 0) :
    ∃ P J : M d, P ≠ 0 ∧ star P = P ∧ P*P=P ∧ star J = -J ∧
      P*J=J ∧ J*P=J ∧ J*J= -P ∧
      ∀ B, Commute X B → Commute P B ∧ Commute J B := by
  let S := star X * X
  have hn : 0 ≤ S := star_mul_self_nonneg X
  have hs : IsSelfAdjoint S := by show star S = S; simp [S]
  have sn : S ≠ 0 := by
    intro h
    have hh := CStarRing.norm_star_mul_self (x := X)
    rw [show star X * X = 0 from h,norm_zero] at hh
    exact (mul_ne_zero (norm_ne_zero_iff.mpr h0) (norm_ne_zero_iff.mpr h0)) hh.symm
  obtain ⟨r,hr,hpos⟩ : ∃ r ∈ spectrum ℝ S, 0 < r := by
    by_contra! bad
    apply sn
    calc S = cfc id S := (cfc_id ℝ S hs).symm
         _ = cfc (0 : ℝ → ℝ) S := cfc_congr fun x h =>
           le_antisymm (bad x h) (spectrum_nonneg_of_nonneg hn h)
         _ = 0 := cfc_zero ℝ S
  let f : ℝ → ℝ := fun x => if x = r then 1 else 0
  have hf : ContinuousOn f (spectrum ℝ S) := Matrix.finite_real_spectrum.continuousOn _
  let P := cfc f S
  have p0 : P ≠ 0 := by
    intro he
    have ez : cfc f S = cfc (0 : ℝ → ℝ) S := he.trans (cfc_zero ℝ S).symm
    have h := eqOn_of_cfc_eq_cfc ez hf continuousOn_const hs hr
    simp [f] at h
  have pp : P * P = P := by
    unfold P
    rw [←cfc_mul f f S hf hf]
    apply cfc_congr
    intro x _
    simp [f]
  have hp : star P = P := (show IsSelfAdjoint P from cfc_predicate f S).star_eq
  have sp : S * P = r • P := by
    calc S * P = cfc id S * cfc f S := by rw [cfc_id ℝ S hs]
         _ = cfc (fun x => id x * f x) S := (cfc_mul id f S continuousOn_id hf).symm
         _ = cfc (fun x => r * f x) S := by
           apply cfc_congr
           intro x _
           by_cases e : x = r <;> simp [e,f]
         _ = r • P := cfc_const_mul r f S hf
  have comm (B : M d) (h : Commute X B) : Commute P B := by
    apply Commute.cfc_real
    show Commute (star X * X) B
    rw [hx]
    exact h.neg_left.mul_left h
  have px := (comm X (Commute.refl _)).eq
  let a : ℝ := (Real.sqrt r)⁻¹
  let J := a • (X*P)
  have scale : a*(a*r) = 1 := by
    rw [←mul_assoc,show a*a=r⁻¹ from by
      simp only [a,←mul_inv,Real.mul_self_sqrt hpos.le],inv_mul_cancel₀ hpos.ne']
  refine ⟨P,J,p0,hp,pp,?_,?_,?_,?_,fun B h => ⟨comm B h,(h.mul_left (comm B h)).smul_left _⟩⟩
  · simp [J,star_mul,hp,hx,px]
  · rw [show J = a • (X*P) from rfl,mul_smul_comm,←mul_assoc,px,mul_assoc,pp]
  · rw [show J = a • (X*P) from rfl,smul_mul_assoc,mul_assoc,pp]
  · have t : X*X*P = -(r • P) := by
      unfold S at sp
      rw [hx,neg_mul,neg_mul] at sp
      exact neg_eq_iff_eq_neg.mp sp
    unfold J
    rw [smul_mul_assoc,mul_smul_comm,←mul_assoc, mul_assoc X P X, px,
      ←mul_assoc X X P, t,neg_mul,smul_mul_assoc,pp,smul_neg,smul_neg,
      smul_smul,smul_smul,mul_assoc,scale,one_smul]

private lemma vMul (x y : O d) : (x*y).val = x.val*y.val := rfl
private lemma vOne : (1 : O d).val = 1 := rfl
private lemma vInv (x : O d) : (x⁻¹).val = star x.val := rfl
private lemma vPow (x : O d) (m : ℕ) : (x^m).val = x.val^m := by
  induction m with
  | zero => rw [pow_zero,pow_zero,vOne]
  | succ m ih => rw [pow_succ,pow_succ,vMul,ih]

private lemma transport {X B : M d} {g : O d}
    (h : Commute B (star g.val * X * g.val)) :
    Commute X (g.val * B * star g.val) := by
  have q := congrArg (fun z => g.val * z * star g.val) h.eq.symm
  have e := g.property.2
  change X * (g.val * B * star g.val) = (g.val * B * star g.val) * X
  simpa only [show ∀ a : M d, g.val * (star g.val * a) = a from fun a => by rw [←mul_assoc,e,one_mul],
    mul_assoc, e, mul_one, one_mul] using q

private noncomputable def rot (P J : M d) (t : ℝ) : M d :=
  1 + (Real.cos t - 1) • P + Real.sin t • J

private lemma torsion (X : M d) (hx : star X = -X) (h0 : X ≠ 0)
    (m : ℕ) (hm : 1 < m) :
    ∃ b : O d, b ≠ 1 ∧ b^m = 1 ∧ ∀ B, Commute X B → Commute b.val B := by
  obtain ⟨P,J,p0,hp,pp,hj,pj,jp,jj,comm⟩ := block X hx h0
  have add (s t : ℝ) : rot P J s * rot P J t = rot P J (s+t) := by
    simp only [rot,Real.cos_add,Real.sin_add,add_mul,mul_add,mul_one,one_mul,
      smul_mul_assoc,mul_smul_comm,pp,pj,jp,jj,smul_neg]
    module
  have adj (s : ℝ) : star (rot P J s) = rot P J (-s) := by
    simp [rot, hp, hj]
  have zero : rot P J 0 = 1 := by simp [rot]
  let t := 2*Real.pi / m
  have unit : rot P J t ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
    apply Matrix.mem_unitaryGroup_iff.mpr
    rw [adj,add,add_neg_cancel,zero]
  let b : O d := ⟨rot P J t,unit⟩
  refine ⟨b,?_,?_,?_⟩
  · intro h
    have ht : rot P J t = 1 := congrArg Subtype.val h
    have e : rot P J t + star (rot P J t) = 1+1 + (2*(Real.cos t-1)) • P := by
      rw [adj]
      simp only [rot,Real.cos_neg,Real.sin_neg,neg_smul]
      module
    rw [ht,star_one] at e
    have z := add_left_cancel (show (1:M d)+1+(2*(Real.cos t-1)) • P = 1+1+0 from by
      rw [add_zero]; exact e.symm)
    have m2 : (2:ℝ) ≤ m := by exact_mod_cast hm
    have plt : t ≤ Real.pi := by
      apply (div_le_iff₀ (by positivity : (0:ℝ) < m)).mpr
      nlinarith [Real.pi_pos]
    have t0 : 0 < t := by unfold t; positivity
    have lt := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl plt t0
    rw [Real.cos_zero] at lt
    exact (smul_ne_zero (by linarith : 2*(Real.cos t-1) ≠ 0) p0) z
  · have hpow (k : ℕ) : (rot P J t)^k = rot P J (k*t) := by
      induction k with
      | zero => simp [zero]
      | succ k ih => rw [pow_succ,ih,add,Nat.cast_succ,add_mul,one_mul]
    apply Subtype.ext
    rw [vPow,vOne]
    change (rot P J t)^m = 1
    have ht : (m:ℝ)*t = 2*Real.pi := by
      unfold t
      exact mul_div_cancel₀ _ (by positivity)
    rw [hpow,ht]
    simp [rot]
  · intro B hB
    obtain ⟨u,v⟩ := comm B hB
    exact ((Commute.one_left B).add_left (u.smul_left _)).add_left (v.smul_left _)

private lemma rigid_of_max {G : Subgroup (O d)} (hg : maximal G) : rigid G := by
  have : Finite G := hg.1
  intro X hx hc
  by_contra h0
  obtain ⟨b,hb,bpow,comm⟩ := torsion X hx h0 (Nat.card G + 1)
    (by have : 0 < Nat.card G := Nat.card_pos; omega)
  have cc (g : O d) (mem : g ∈ G) : Commute b (g*b*g⁻¹) := by
    have cu := comm _ (hc g⁻¹ (G.inv_mem mem))
    rw [vInv,star_star] at cu
    have c := comm _ (transport (g := g) cu)
    apply Subtype.ext
    simpa only [vMul,vInv] using c.eq
  obtain ⟨H,fin,le,mem⟩ := extension G b
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨_,Nat.succ_pos _,bpow⟩) cc
  rw [hg.2 H fin le] at mem
  have po : b ^ Nat.card G = 1 :=
    congrArg (fun x : G => x.val) (pow_card_eq_one' (x := (⟨b,mem⟩ : G)))
  rw [pow_succ,po,one_mul] at bpow
  exact hb bpow

private lemma delta (x y : O d) :
    ‖(x*y⁻¹).val - 1‖ = ‖x.val - y.val‖ := by
  rw [vMul,← CStarRing.norm_mul_coe_unitary (x.val - y.val) y⁻¹,sub_mul]
  rw [←vMul y, mul_inv_cancel, vOne]

private lemma delta_conj (x y : O d) :
    ‖(x*y*x⁻¹).val - 1‖ = ‖y.val - 1‖ := by
  rw [delta,vMul,←CStarRing.norm_coe_unitary_mul x (y.val - 1),mul_sub,mul_one]

private lemma gap_comm (x y : O d) :
    ‖((x*y)*(y*x)⁻¹).val - 1‖ ≤ 2*‖x.val-1‖*‖y.val-1‖ := by
  rw [delta,vMul,vMul]
  rw [show x.val*y.val - y.val*x.val =
    (x.val-1)*(y.val-1) - (y.val-1)*(x.val-1) by noncomm_ring]
  exact (norm_sub_le ..).trans ((add_le_add (norm_mul_le ..) (norm_mul_le ..)).trans_eq (by ring))

private lemma nonzero_skew (x : O d) (h : ‖x.val-1‖ < 1/2) (e : x ≠ 1) :
    x.val - star x.val ≠ 0 := by
  intro bad
  have eq : x.val * x.val = 1 := by
    have z := x.property.1
    rwa [← sub_eq_zero.mp bad] at z
  have pos : 0 < ‖x.val-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun t => e (Subtype.ext t)))
  have sub : (x.val-1)*(x.val-1) = (-2:ℝ) • (x.val-1) := by
    simp only [sub_mul,mul_sub,eq,one_mul,mul_one,neg_smul,two_smul]
    abel
  have u := norm_mul_le (x.val-1) (x.val-1)
  rw [sub,norm_smul,Real.norm_eq_abs] at u
  norm_num at u
  nlinarith

private lemma commute_diff (x y : O d) (h : Commute x y) :
    Commute (x.val - star x.val) (y.val - star y.val) := by
  have lift {a b : O d} (e : Commute a b) : Commute a.val b.val :=
    congrArg Subtype.val e.eq
  rw [← vInv, ←vInv]
  exact ((lift h).sub_right (lift h.inv_right)).sub_left
    ((lift h.inv_left).sub_right (lift h.inv_left.inv_right))

private theorem separation {G H : Subgroup (O d)} (h : rigid G) (le : G ≤ H)
    (f : Finite H) (z : O d) (hz : z ∈ H) (hne : z ≠ 1) : 1/2 ≤ ‖z.val-1‖ := by
  classical
  let S := (Set.finite_coe_iff.mp f).toFinset.erase 1
  have mem (x : O d) : x ∈ S ↔ x ≠ 1 ∧ x ∈ H := by simp [S]
  have nz := (mem z).mpr ⟨hne,hz⟩
  obtain ⟨x,hx,small⟩ := S.exists_min_image (fun g => ‖g.val-1‖) ⟨z,nz⟩
  obtain ⟨xn,xH⟩ := (mem x).mp hx
  by_contra! hbad
  have tiny := (small z nz).trans_lt hbad
  apply nonzero_skew x tiny xn
  apply h
  · simp
  intro g hg
  let y := g*x*g⁻¹
  have gH := le hg
  have yH : y ∈ H := H.mul_mem (H.mul_mem gH xH) (H.inv_mem gH)
  have c : Commute x y := by
    by_contra e
    have ne : x*y*(y*x)⁻¹ ≠ 1 := fun eq => e (mul_inv_eq_one.mp eq)
    have hs := small _ ((mem _).mpr ⟨ne,
      H.mul_mem (H.mul_mem xH yH) (H.inv_mem (H.mul_mem yH xH))⟩)
    have p := hs.trans (gap_comm x y)
    rw [show ‖y.val-1‖ = ‖x.val-1‖ from delta_conj g x] at p
    have t : 0 < ‖x.val-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun t => xn (Subtype.ext t)))
    nlinarith
  have r := commute_diff x y c
  simpa only [y,vMul,vInv,star_mul,star_star,mul_sub,sub_mul,mul_assoc] using r

/-- Matrix units give a dimension-explicit comparison with the entry norm. -/
private lemma single_le (i j : Fin d) (r : ℝ) :
    ‖Matrix.single i j r‖ ≤ |r| := by
  have norm (a : Fin d) : ‖Matrix.single j j (1 : ℝ)‖ =
      ‖Matrix.single a j (1 : ℝ)‖ * ‖Matrix.single a j (1 : ℝ)‖ := by
    rw [← CStarRing.norm_star_mul_self,Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_single,star_one,Matrix.single_mul_single_same,one_mul]
  have t : ‖Matrix.single i j (1 : ℝ)‖ ≤ 1 := by
    have q : ‖Matrix.single j j (1:ℝ)‖ ≤ 1 := by nlinarith [norm j]
    nlinarith [norm i]
  rw [show Matrix.single i j r = r • Matrix.single i j (1:ℝ) by
    rw [Matrix.smul_single,smul_eq_mul,mul_one],norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) t

private lemma quant (x y r : ℝ) (hr : 0 < r) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (n : ℕ) (hn : (n : ℝ) = 2*r)
    (he : min ⌊(x+1)*r⌋₊ n = min ⌊(y+1)*r⌋₊ n) : |x-y| ≤ 1/r := by
  have ax := abs_le.mp hx
  have ay := abs_le.mp hy
  have ux := Nat.floor_le (show 0 ≤ (x+1)*r from mul_nonneg (by linarith) hr.le)
  have uy := Nat.floor_le (show 0 ≤ (y+1)*r from mul_nonneg (by linarith) hr.le)
  have bx : ⌊(x+1)*r⌋₊ ≤ n := by
    apply Nat.cast_le (α := ℝ) |>.mp
    nlinarith
  have by' : ⌊(y+1)*r⌋₊ ≤ n := by
    apply Nat.cast_le (α := ℝ) |>.mp
    nlinarith
  rw [min_eq_left bx,min_eq_left by'] at he
  have lx := Nat.lt_floor_add_one ((x+1)*r)
  have ly := Nat.lt_floor_add_one ((y+1)*r)
  rw [he] at lx ux
  rw [abs_le]
  constructor
  · rw [← neg_div,div_le_iff₀ hr]
    linarith
  · rw [le_div_iff₀ hr]
    linarith

private lemma close {g h : O d} (eq : cell g = cell h) : ‖g.val - h.val‖ ≤ 1/16 := by
  have hr : 0 < (resolution d : ℝ) := by unfold resolution; positivity
  have entry (a : O d) (i j : Fin d) : |a.val i j| ≤ 1 := by
    simpa only [Real.norm_eq_abs] using entry_norm_bound_of_unitary a.property i j
  have one (i j : Fin d) : |g.val i j - h.val i j| ≤ 1/(resolution d : ℝ) :=
    quant _ _ _ hr (entry _ _ _) (entry _ _ _) (2 * resolution d) (by push_cast; rfl)
      (congrArg Fin.val (congrFun (congrFun eq i) j))
  calc
    _ = ‖∑ i, ∑ j, Matrix.single i j (g.val i j - h.val i j)‖ :=
      congrArg norm (Matrix.matrix_eq_sum_single (g.val-h.val))
    _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, 1/(resolution d : ℝ) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
        (single_le _ _ _).trans (one i j))
    _ ≤ 1/16 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hr]
      unfold resolution
      push_cast
      nlinarith

private lemma distinct {G H : Subgroup (O d)} (h : rigid G) (le : G ≤ H)
    (f : Finite H) {x y : O d} (hx : x ∈ H) (hy : y ∈ H) (near : ‖x.val-y.val‖ < 1/2) :
    x = y := by
  by_contra e
  have t := separation h le f _ (H.mul_mem hx (H.inv_mem hy))
    (fun a => e (mul_inv_eq_one.mp a))
  rw [delta] at t
  exact (not_lt.mpr t) near

private lemma card_cells (d : ℕ) : Nat.card (Cell d) = bound d := by
  rw [Nat.card_eq_fintype_card]
  simp [Cell,bound,pow_mul]

private lemma bounded {G H : Subgroup (O d)} (h : rigid G) (le : G ≤ H) (f : Finite H) :
    Nat.card H ≤ bound d := by
  rw [← card_cells]
  apply Nat.card_le_card_of_injective (fun g : H => cell g.val)
  intro x y e
  exact Subtype.ext (distinct h le f x.property y.property ((close e).trans_lt (by norm_num)))

private theorem check_iff (G : Subgroup (O d)) (f : Finite G) : maximal G ↔ passes G := by
  constructor
  · intro hg
    have h := rigid_of_max hg
    refine ⟨bounded h le_rfl f,h,?_⟩
    intro k _ u hu le
    let H : Subgroup (O d) := {
      carrier := Set.range u
      one_mem' := hu.1
      inv_mem' := by rintro _ ⟨i,rfl⟩; exact hu.2.1 i
      mul_mem' := by rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩; exact hu.2.2 i j }
    have hfin : Finite H := Set.finite_coe_iff.mpr (Set.finite_range u)
    have eq := hg.2 H hfin le
    change H ≤ G
    exact eq.le
  · rintro ⟨_,hr,ht⟩
    refine ⟨f,?_⟩
    intro H hf le
    let e := (Finite.equivFin H).symm
    let u := fun i => (e i).val
    have hrange : Set.range u = (H : Set (O d)) := by
      ext x
      constructor
      · rintro ⟨i,rfl⟩; exact (e i).property
      · intro hx
        exact ⟨e.symm ⟨x,hx⟩,by simp [u]⟩
    have table : closedTable u := by
      rw [closedTable,hrange]
      exact ⟨H.one_mem,fun i => H.inv_mem (e i).property,fun i j =>
        H.mul_mem (e i).property (e j).property⟩
    have hh := ht _ (bounded hr le hf) u table
    rw [hrange] at hh
    exact le_antisymm (hh le) le

private lemma mul_bound (a b c e : O d) :
    ‖(a*b).val - (c*e).val‖ ≤ ‖a.val - c.val‖ + ‖b.val-e.val‖ := by
  calc
    _ = ‖(a.val-c.val)*b.val + c.val*(b.val-e.val)‖ := by
      rw [vMul,vMul,sub_mul,mul_sub,sub_add_sub_cancel]
    _ ≤ _ := by
      simpa only [CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul]
        using norm_add_le ((a.val-c.val)*b.val) (c.val*(b.val-e.val))

/-- Rounding each matrix independently recovers group multiplication:
the discrepancy for products is at most three times the mesh bound. -/
private lemma matching {G H : Subgroup (O d)} (_hg : maximal G) (hh : maximal H)
    (e : signature G = signature H) :
    ∃ b : G → O d, (Set.range b = (H : Set (O d))) ∧
      (∀ x y, b (x*y) = b x * b y) ∧ ∀ x, ‖(b x).val - x.val.val‖ ≤ 1/16 := by
  have ha (x : G) : ∃ y ∈ H, cell y = cell x.val := by
    have ht : cell x.val ∈ signature G := ⟨x.val,x.property,rfl⟩
    rwa [e] at ht
  choose b hb he using ha
  have nr (x : G) := close (he x)
  refine ⟨b,?_,?_,nr⟩
  · ext y
    constructor
    · rintro ⟨x,rfl⟩; exact hb x
    · intro hy
      have t : cell y ∈ signature H := ⟨y,hy,rfl⟩
      rw [← e] at t
      obtain ⟨x,hx,ex⟩ := t
      exact ⟨⟨x,hx⟩,distinct (rigid_of_max hh) le_rfl hh.1 (hb _) hy ((close ((he ⟨x,hx⟩).trans ex)).trans_lt (by norm_num))⟩
  · intro x y
    apply distinct (rigid_of_max hh) le_rfl hh.1 (hb _) (H.mul_mem (hb x) (hb y))
    have p := mul_bound (b x) (b y) x.val y.val
    have u : ‖(b x*b y).val - (x*y).val.val‖ ≤ 1/16+1/16 :=
      p.trans (add_le_add (nr x) (nr y))
    have t := norm_sub_le_norm_sub_add_norm_sub (b (x*y)).val (x*y).val.val (b x*b y).val
    rw [norm_sub_rev (x*y).val.val (b x*b y).val] at t
    linarith [nr (x*y)]

/-- Average the almost-identity matrices. The average still lies strictly
inside the ball of invertibility around the identity. -/
private lemma averaging (G : Subgroup (O d)) [Fintype G] (b : G → O d)
    (mul : ∀ x y, b (x*y) = b x*b y) (nr : ∀ x, ‖(b x).val-x.val.val‖ ≤ 1/16) :
    ∃ A : M d, IsUnit A ∧ ∀ g : G, A * g.val.val = (b g).val * A := by
  let a : G → M d := fun g => (b g * g.val⁻¹).val
  let r := (Fintype.card G : ℝ)
  have hr : 0 < r := by unfold r; positivity
  let A := r⁻¹ • ∑ g, a g
  refine ⟨A,?_,?_⟩
  · have near : ‖A-1‖ ≤ 1/16 := by
      have s : A-1 = r⁻¹ • ∑ g : G, (a g - 1) := by
        rw [Finset.sum_sub_distrib,smul_sub,Finset.sum_const,Finset.card_univ]
        rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,show (Fintype.card G:ℝ)=r from rfl,
          inv_mul_cancel₀ hr.ne',one_smul]
      rw [s,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
      calc
        _ ≤ r⁻¹ * ∑ _g : G, (1/16 : ℝ) := by
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun g _ => ?_)) (by positivity)
          rw [show a g = (b g * g.val⁻¹).val from rfl,delta]
          exact nr g
        _ = 1/16 := by
          rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
            show (Fintype.card G : ℝ) = r from rfl,inv_mul_cancel_left₀ hr.ne']
    have h : ‖1 - A‖ < 1 := by rw [norm_sub_rev]; linarith
    simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one h
  · intro g
    have t (x : G) : a (g*x) * g.val.val = (b g).val * a x := by
      unfold a
      rw [mul,Subgroup.coe_mul,←vMul,←vMul]
      congr 1
      group
    unfold A
    rw [smul_mul_assoc, mul_smul_comm, Finset.sum_mul,Finset.mul_sum]
    rw [← Equiv.sum_comp (Equiv.mulLeft g) (fun x => a x * g.val.val)]
    exact congrArg (fun z : M d => r⁻¹ • z) (Finset.sum_congr rfl fun x _ => t x)

/-- Replace an invertible intertwiner by its orthogonal polar factor. -/
private lemma polar (A : M d) (ha : IsUnit A) :
    ∃ u : O d, ∀ x y : O d, A*x.val = y.val*A → u*x*u⁻¹=y := by
  let S := star A * A
  let P := CFC.sqrt S
  have sq : P * P = S := CFC.sqrt_mul_sqrt_self S (star_mul_self_nonneg _)
  have sa : star P = P := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg S)).star_eq
  have pi : IsUnit P := isUnit_of_mul_isUnit_left
    (show IsUnit (P * P) from sq.symm ▸ ha.star.mul ha)
  have pd := (Matrix.isUnit_iff_isUnit_det P).mp pi
  have inv1 := Matrix.nonsing_inv_mul P pd
  have inv2 := Matrix.mul_nonsing_inv P pd
  have sai : star P⁻¹ = P⁻¹ := by
    rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_nonsing_inv,
      ← Matrix.star_eq_conjTranspose,sa]
  have orth : A * P⁻¹ ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    rw [star_mul,sai,mul_assoc,←mul_assoc (star A),show star A * A = P*P from sq.symm,
      mul_assoc P P,inv2,mul_one,inv1]
  let u : O d := ⟨A * P⁻¹,orth⟩
  refine ⟨u,?_⟩
  intro x y e
  have adj : star A * y.val = x.val * star A := by
    have t := congrArg star e
    rw [star_mul,star_mul] at t
    calc
      _ = x.val * (star x.val * star A) * y.val := by
        rw [←mul_assoc,x.property.2,one_mul]
      _ = _ := by rw [t,mul_assoc,mul_assoc,y.property.1,mul_one]
  have sc : Commute S x.val := by
    change star A * A * x.val = x.val * (star A * A)
    rw [mul_assoc,e,←mul_assoc,adj,mul_assoc]
  have pc : Commute P x.val := by
    unfold P
    rw [CFC.sqrt_eq_cfc]
    exact sc.cfc_nnreal _
  have ic : P⁻¹ * x.val = x.val * P⁻¹ := by
    calc
      _ = P⁻¹ * (x.val * P) * P⁻¹ := by rw [mul_assoc,mul_assoc,inv2,mul_one]
      _ = _ := by rw [←pc.eq,←mul_assoc,inv1,one_mul]
  apply (mul_inv_eq_iff_eq_mul).mpr
  apply Subtype.ext
  change A * P⁻¹ * x.val = y.val * (A * P⁻¹)
  rw [mul_assoc,ic,←mul_assoc,e,mul_assoc]

private theorem equivalent_of_signature {G H : Subgroup (O d)}
    (hg : maximal G) (hh : maximal H) (he : signature G = signature H) : equivalent G H := by
  classical
  have : Finite G := hg.1
  let _ := Fintype.ofFinite G
  obtain ⟨b,range,mul,near⟩ := matching hg hh he
  obtain ⟨A,ha,inter⟩ := averaging G b mul near
  obtain ⟨u,w⟩ := polar A ha
  have e (x : G) : u*x.val*u⁻¹ = b x := w _ _ (inter x)
  refine ⟨u,fun g => ?_⟩
  change g ∈ G ↔ u*g*u⁻¹ ∈ (H : Set (O d))
  rw [← range]
  constructor
  · exact fun h => ⟨⟨g,h⟩,(e ⟨g,h⟩).symm⟩
  · rintro ⟨x,h⟩
    rw [← e] at h
    exact (mul_left_cancel (mul_right_cancel h) : x.val = g) ▸ x.property

private theorem list_classes (d : ℕ) :
    ∃ R : Finset (Subgroup (O d)), R.card ≤ 2 ^ bound d ∧
      (∀ G ∈ R, maximal G) ∧ ∀ G, maximal G → ∃ H ∈ R, equivalent G H := by
  classical
  let S := Finset.univ.filter (fun s : Set (Cell d) =>
    ∃ G : Subgroup (O d), maximal G ∧ signature G = s)
  have chooseG (s : S) : ∃ G : Subgroup (O d), maximal G ∧ signature G = s.val :=
    (Finset.mem_filter.mp s.property).2
  choose rep hrep eq using chooseG
  refine ⟨Finset.univ.image rep,?_,?_,?_⟩
  · have c : Fintype.card (Cell d) = bound d := by
      rw [←Nat.card_eq_fintype_card,card_cells]
    apply Finset.card_image_le.trans
    rw [Finset.card_univ,Fintype.card_coe]
    simpa only [Fintype.card_set,c] using Finset.card_le_univ S
  · intro G h
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp h
    exact hrep s
  · intro G h
    have mem : signature G ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,G,h,rfl⟩
    let s : S := ⟨signature G,mem⟩
    exact ⟨rep s,Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩,
      equivalent_of_signature h (hrep s) (eq s).symm⟩

end PointGroups

theorem OMA.solution : type_of% @OMA.S_mo_392733.main := by
  intro d _
  exact ⟨PointGroups.check_iff,fun _ _ => PointGroups.equivalent_of_signature,
    PointGroups.list_classes d⟩
