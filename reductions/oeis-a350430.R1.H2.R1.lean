import OMAReductions.R_oeis_a350430_R1

/-!
This reduction formalizes the classical local constraints on sixth powers at
2, 3 and 7, and their effect on the exact number of unordered representations.
See Lander, Parkin and Selfridge, "A Survey of Equal Sums of Like Powers"
(1967), section 6. Credit for the catalog reduction: @SebasBlackburn.
-/
namespace OMA.R_oeis_a350430_R1_H2_R1
open OMA.S_oeis_a350430

private lemma mem_ways {N : ℕ} {s : Finset ℕ} :
    s ∈ ((Finset.Icc 1 N).powersetCard 6).filter (fun a => ∑ x ∈ a, x ^ 6 = N ^ 6) ↔
      s ⊆ Finset.Icc 1 N ∧ s.card = 6 ∧ ∑ x ∈ s, x ^ 6 = N ^ 6 := by
  simp [Finset.mem_powersetCard, and_assoc]

/-- The indicators of the terms prime to p count the sixth-power residues. -/
private lemma count_mod {p m : ℕ}
    (hr : ∀ x : ℕ, x^6 ≡ (if p ∣ x then 0 else 1) [MOD m]) (s : Finset ℕ) :
    (∑ x ∈ s, x^6) ≡ (s.filter fun x => ¬p ∣ x).card [MOD m] := by
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.filter_insert]
    by_cases hv : p ∣ a <;> simpa [hv, ha, Finset.mem_filter, add_comm] using (hr a).add ih

namespace Local
open scoped Classical

open Polynomial

/-- A polynomial with unit linear coefficient and all its other coefficients
divisible by p permutes the residues modulo every power of p. -/
private theorem permutation {p a : ℕ} (pp : 0<p) (cop : a.Coprime p) (k : ℕ)
    (Q : Polynomial (ZMod (p^k))) :
    Function.Surjective (fun x : ZMod (p^k) => a*x+p*Q.eval x) := by
  have : NeZero (p^k) := ⟨(pow_pos pp _).ne'⟩
  apply Finite.surjective_of_injective
  intro x y eq
  obtain ⟨d,ed⟩ := Polynomial.sub_dvd_eval_sub x y Q
  have h : (a+p*d.val).Coprime (p^k) :=
    ((Nat.coprime_add_mul_left_left a p d.val).mpr cop).pow_right k
  have hu : IsUnit ((a:ZMod (p^k))+p*d) := by
    simpa only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val] using
      (ZMod.isUnit_iff_coprime _ _).mpr h
  apply sub_eq_zero.mp
  apply hu.mul_right_cancel
  change (a:ZMod (p^k))*x+p*Q.eval x=a*y+p*Q.eval y at eq
  linear_combination eq - (p:ZMod (p^k))*ed

private theorem root_from_polynomial {p m a h n : ℕ} (pp : 0<p) (cop : a.Coprime p)
    (Q : Polynomial ℕ) (expand : ∀ t : ℕ, (1+h*t)^6 = 1+m*(a*t+p*Q.eval t))
    (hn : n%m=1) (k : ℕ) : ∃ x : ℕ, x^6 ≡ n [MOD p^k] := by
  have : NeZero (p^k) := ⟨(pow_pos pp _).ne'⟩
  let f := Nat.castRingHom (ZMod (p^k))
  obtain ⟨z,ez⟩ := permutation pp cop k (Q.map f) (n/m)
  have e : a*z.val+p*Q.eval z.val ≡ n/m [MOD p^k] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    have ev := Polynomial.eval_map_apply (p:=Q) f z.val
    change ((Q.map f).eval (z.val:ZMod (p^k))) = (↑(Q.eval z.val):ZMod (p^k)) at ev
    rw [ZMod.natCast_zmod_val] at ev
    simpa only [ZMod.natCast_zmod_val,←ev] using ez
  refine ⟨1+h*z.val,?_⟩
  rw [expand]
  have b := Nat.mod_add_div n m
  rw [hn] at b
  exact ((e.mul_left m).add_left 1).trans (show 1+m*(n/m) ≡ n [MOD p^k] by rw [b])

/-- Units equal to one modulo 8, 9 or 7 are sixth powers at every precision
at the respective prime 2, 3 or 7. -/
theorem local_unit_root (p m : ℕ) (cases : (p,m)=(2,8) ∨ (p,m)=(3,9) ∨ (p,m)=(7,7))
    {n : ℕ} (unit : n%m=1) (k : ℕ) : ∃ x : ℕ, x^6 ≡ n [MOD p^k] := by
  rcases cases with e|e|e <;> cases e
  · apply root_from_polynomial (p:=2) (m:=8) (a:=3) (h:=4) (by decide) (by decide)
      (15*X^2+80*X^3+240*X^4+384*X^5+256*X^6) _ unit
    intro t; simp; ring
  · apply root_from_polynomial (p:=3) (m:=9) (a:=2) (h:=3) (by decide) (by decide)
      (5*X^2+20*X^3+45*X^4+54*X^5+27*X^6) _ unit
    intro t; simp; ring
  · apply root_from_polynomial (p:=7) (m:=7) (a:=6) (h:=7) (by decide) (by decide)
      (15*X^2+140*X^3+735*X^4+2058*X^5+2401*X^6) _ unit
    intro t; simp; ring

private theorem parameters {p m : ℕ} (h : ((p,m)=(2,8) ∨ (p,m)=(3,9) ∨ (p,m)=(7,7))) :
    1<p ∧ 6 < m ∧ m∣p^6 ∧ ∀ x : ℕ, x^6 % m = if p∣x then 0 else 1 := by
  rcases h with e|e|e <;> cases e
  all_goals refine ⟨by decide,by decide,by decide,fun x => ?_⟩
  · have h : ∀ i : Fin 8, i.val^6 % 8 = if 2∣i.val then 0 else 1 := by decide
    have d : 2∣x%8 ↔ 2∣x := by omega
    simpa [Nat.pow_mod,d] using h ⟨x%8,Nat.mod_lt _ (by decide)⟩
  · have h : ∀ i : Fin 9, i.val^6 % 9 = if 3∣i.val then 0 else 1 := by decide
    have d : 3∣x%9 ↔ 3∣x := by omega
    simpa [Nat.pow_mod,d] using h ⟨x%9,Nat.mod_lt _ (by decide)⟩
  · have h : ∀ i : Fin 7, i.val^6 % 7 = if 7∣i.val then 0 else 1 := by decide
    have d : 7∣x%7 ↔ 7∣x := by omega
    simpa [Nat.pow_mod,d] using h ⟨x%7,Nat.mod_lt _ (by decide)⟩


private theorem scale (xs : List ℕ) (c : ℕ) :
    ((xs.map (c*·)).map (·^6)).sum = c^6*(xs.map (·^6)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,mul_pow,Nat.mul_add]

private theorem unscale {p : ℕ} (xs : List ℕ) (all : ∀ x∈xs, p∣x) :
    (xs.map (·/p)).map (p*·) = xs := by
  rw [List.map_map,List.map_congr_left (g:=id) (by
    intro x hx
    exact Nat.mul_div_cancel' (all x hx)),List.map_id]

private theorem unit_count {p m n k : ℕ} (h : ((p,m)=(2,8) ∨ (p,m)=(3,9) ∨ (p,m)=(7,7))) {xs : List ℕ}
    (size : xs.length ≤ 6) (eq : (xs.map (·^6)).sum ≡ n [MOD p^(k+6)]) :
    n%m = (xs.filter (fun t => !(p∣t))).length := by
  obtain ⟨_,mb,div,res⟩ := parameters h
  have cnt (ys : List ℕ) : (ys.map (·^6)).sum ≡ (ys.filter (fun t => !(p∣t))).length [MOD m] := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      by_cases d : p∣y
      · have e : y^6 ≡ 0 [MOD m] := by simpa [Nat.ModEq,d] using res y
        simpa [d] using e.add ih
      · have e : y^6 ≡ 1 [MOD m] := by simpa [Nat.ModEq,d,Nat.mod_eq_of_lt (by omega : 1 < m)] using res y
        simpa [d,Nat.add_comm] using e.add ih
  have c := (cnt xs).symm.trans (eq.of_dvd (div.trans (pow_dvd_pow p (by omega : 6≤k+6))))
  have le := List.length_filter_le (fun t : ℕ => !(p∣t)) xs
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt (show (xs.filter (fun t => !(p∣t))).length < m by omega)] using c.symm

/-- At a precision of at least six digits, either the unit count is 1,...,r or
every summand has a factor p and division removes one block of six digits. -/
theorem block_test {p m r k n : ℕ} (h : ((p,m)=(2,8) ∨ (p,m)=(3,9) ∨ (p,m)=(7,7))) (hr : r≤6) :
    let soluble (p r k n : ℕ) : Prop :=
      ∃ xs : List ℕ, xs.length = r ∧ (xs.map (·^6)).sum ≡ n [MOD p^k]
    soluble p r (k+6) n ↔ (0<n%m ∧ n%m≤r) ∨
      (p^6∣n ∧ soluble p r k (n/p^6)) := by
  intro soluble
  obtain ⟨pp,mb,_,_⟩ := parameters h
  constructor
  · rintro ⟨xs,len,eq⟩
    have d := unit_count h (len ▸ hr) eq
    by_cases pos : 0<n%m
    · exact Or.inl ⟨pos,d ▸ len ▸ List.length_filter_le _ _⟩
    right
    have none : (xs.filter (fun t => !(p∣t)))=[] := List.length_eq_zero_iff.mp (by omega)
    have units (x : ℕ) (hx : x∈xs) : p∣x := by
      by_contra miss
      have hit : x∈xs.filter (fun t => !(p∣t)) := List.mem_filter.mpr ⟨hx,by simp [miss]⟩
      simp [none] at hit
    let ys := xs.map (·/p)
    have e := scale ys p
    rw [show ys.map (p*·)=xs from unscale xs units] at e
    have div : p^6 ∣ n := (eq.dvd_iff (pow_dvd_pow p (by omega))).mp (e ▸ dvd_mul_right _ _)
    refine ⟨div,ys,by simpa [ys] using len,?_⟩
    rw [e,←Nat.mul_div_cancel' div,show p^(k+6)=p^6*p^k by rw [pow_add,mul_comm]] at eq
    exact Nat.ModEq.mul_left_cancel' (pow_pos (by omega : 0<p) 6).ne' eq
  · rintro (⟨pos,le⟩|⟨div,ys,len,eq⟩)
    · let u := 1+m*(n/m)
      have hu : u%m=1 := by simp [u,Nat.mod_eq_of_lt (by omega : 1 < m)]
      obtain ⟨x,root⟩ := local_unit_root p m h hu (k+6)
      let d := n%m
      let xs := x :: (List.replicate (d-1) 1 ++ List.replicate (r-d) 0)
      refine ⟨xs,?_,?_⟩
      · simp [xs]; dsimp [d]; omega
      · have sum : (xs.map (·^6)).sum = x^6+(d-1) := by simp [xs]
        have base : u+(d-1)=n := by have e := Nat.mod_add_div n m; dsimp [d,u]; omega
        rw [sum,←base]
        exact root.add_right _
    · refine ⟨ys.map (p*·),by simpa using len,?_⟩
      rw [scale,show p^(k+6)=p^6*p^k by rw [pow_add,mul_comm]]
      have e : p^6*(n/p^6)=n := Nat.mul_div_cancel' div
      exact (eq.mul_left' (p^6)).trans (show p^6*(n/p^6) ≡ n [MOD p^6*p^k] by rw [e])

/-- Complete test at all p-power precisions. The residual unit count is read modulo
8, 9 or 7 after removing whole sixth powers of the corresponding prime. -/
theorem soluble_all_iff {p m r n : ℕ} (h : ((p,m)=(2,8) ∨ (p,m)=(3,9) ∨ (p,m)=(7,7))) (hr : r ≤ 6) :
    let soluble (p r k n : ℕ) : Prop :=
      ∃ xs : List ℕ, xs.length = r ∧ (xs.map (·^6)).sum ≡ n [MOD p^k]
    (∀ k, soluble p r k n) ↔ n=0 ∨ ∃ j u : ℕ, n=p^(6*j)*u ∧ 0<u%m ∧ u%m≤r := by
  intro soluble
  obtain ⟨pp,mb,divM,_⟩ := parameters h
  have B : 1<p^6 := one_lt_pow₀ pp (by decide)
  constructor
  · intro all
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases zero : n=0
      · exact Or.inl zero
      by_cases good : 0<n%m ∧ n%m≤r
      · exact Or.inr ⟨0,n,by simp,good⟩
      have down (k : ℕ) := ((block_test h hr).mp (all (k+6))).resolve_left good
      have dd := (down 0).1
      have lt : n/p^6 < n := Nat.div_lt_self (by omega) B
      rcases ih (n/p^6) lt (fun k => (down k).2) with vz|⟨j,u,e,d,c⟩
      · have mul := Nat.mul_div_cancel' dd; rw [vz,mul_zero] at mul; exact Or.inl mul.symm
      · refine Or.inr ⟨j+1,u,?_,d,c⟩
        calc
          n = p^6*(n/p^6) := (Nat.mul_div_cancel' dd).symm
          _ = _ := by rw [e,show 6*(j+1)=6+6*j by omega,pow_add]; ring
  · rintro (rfl|⟨j,u,rfl,d,c⟩) k
    · exact ⟨List.replicate r 0,by simp,by simp [Nat.ModEq]⟩
    · have high := (block_test (k:=k) h hr).mpr (Or.inl ⟨d,c⟩)
      obtain ⟨xs,len,eq⟩ := high
      refine ⟨xs.map (p^j*·),by simpa using len,?_⟩
      rw [scale,←pow_mul,mul_comm j]
      exact (eq.of_dvd (pow_dvd_pow p (by omega : k≤k+6))).mul_left _

/-- The leading residue of the residual after the unique p-unit is removed. -/
theorem residual_digit {p m n x : ℕ} (rule : ((p,m)=(2,8) ∨ (p,m)=(3,9) ∨ (p,m)=(7,7))) {s : Finset ℕ} (card : s.card=6)
    (mem : x∈s) (sum : ∑ t ∈ s, t^6=n^6) (smaller : x<n) (all : ∀ t∈s.erase x, p∣t) :
    ∃ j u : ℕ, n^6-x^6=p^(6*(j+1))*u ∧ 0<u%m ∧ u%m≤5 := by
  let soluble (p r k n : ℕ) : Prop :=
    ∃ xs : List ℕ, xs.length = r ∧ (xs.map (·^6)).sum ≡ n [MOD p^k]
  let xs := (s.erase x).toList
  let ys := xs.map (·/p)
  have hxs : ∀ t∈xs, p∣t := by simpa only [xs,Finset.mem_toList] using all
  have size : ys.length=5 := by simp [ys,xs,Finset.card_erase_of_mem mem,card]
  have e : n^6-x^6 = p^6*(ys.map (·^6)).sum := by
    have atx := Finset.sum_erase_add s (·^6) mem
    rw [sum] at atx
    rw [←scale ys p,show ys.map (p*·)=xs from unscale xs hxs]
    dsimp [xs]; rw [Finset.sum_map_toList]; omega
  have pos : 0 < n^6-x^6 := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left smaller (by decide))
  have ls (k : ℕ) : soluble p 5 k (ys.map (·^6)).sum := ⟨ys,size,Nat.ModEq.refl _⟩
  rcases (soluble_all_iff rule (by decide)).mp ls with vz|⟨j,u,ev,d,c⟩
  · rw [e,vz,mul_zero] at pos; omega
  · exact ⟨j,u,by rw [e,ev,show 6*(j+1)=6+6*j by omega,pow_add,mul_assoc],d,c⟩

open Filter Topology


theorem class_count_step {p m r : ℕ} (h : ((p,m)=(2,8) ∨ (p,m)=(3,9) ∨ (p,m)=(7,7))) (hr : r ≤ 6) (b : ℕ) :
    let soluble (p r k n : ℕ) : Prop :=
      ∃ xs : List ℕ, xs.length = r ∧ (xs.map (·^6)).sum ≡ n [MOD p^k]
    let classes (p r b : ℕ) : Finset ℕ :=
      (Finset.range (p^(6*b))).filter (soluble p r (6*b))
    (classes p r (b+1)).card = r*(p^6/m)*p^(6*b)+(classes p r b).card := by
  intro soluble classes
  classical
  have pars : 1 < p ∧ 6 < m ∧ m ∣ p^6 := by rcases h with e|e|e <;> cases e <;> decide
  let t := (p^6/m)*p^(6*b)
  let P := Finset.range t ×ˢ Finset.Icc 1 r
  let f := fun v : ℕ × ℕ => m*v.1+v.2
  let U := P.image f
  let V := (classes p r b).image (p^6*·)
  have six : 6*(b+1)=6*b+6 := by omega
  have den : p^(6*(b+1))=p^6*p^(6*b) := by rw [six,pow_add,mul_comm]
  have num : p^(6*(b+1))=m*t := by rw [den]; dsimp [t]; rw [←mul_assoc,Nat.mul_div_cancel' pars.2.2]
  have rangeU {x : ℕ} : x∈U ↔ x<p^(6*(b+1)) ∧ 0<x%m ∧ x%m≤r := by
    rw [num]
    constructor
    · intro h
      obtain ⟨⟨a,d⟩,mem,rfl⟩ := Finset.mem_image.mp h
      have bound := Finset.mem_range.mp (Finset.mem_product.mp mem).1
      obtain ⟨pos,le⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp mem).2
      change m*a+d < m*t ∧ 0<(m*a+d)%m ∧ (m*a+d)%m≤r
      rw [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (by omega : d < m)]
      refine ⟨?_,pos,le⟩
      calc
        _ < m*a+m := Nat.add_lt_add_left (by omega) _
        _ = m*(a+1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ bound
    · rintro ⟨bound,pos,le⟩
      refine Finset.mem_image.mpr ⟨(x/m,x%m),Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,Finset.mem_Icc.mpr ⟨pos,le⟩⟩,?_⟩
      · exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [mul_comm] using bound)
      · dsimp [f]; rw [add_comm,Nat.mod_add_div]
  have rangeV {x : ℕ} : x∈V ↔ x<p^(6*(b+1)) ∧ p^6∣x ∧ soluble p r (6*b) (x/p^6) := by
    rw [den]
    constructor
    · intro h
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨bound,valid⟩ := Finset.mem_filter.mp ha
      exact ⟨Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp bound) (pow_pos (by omega) _),
        dvd_mul_right _ _,by simpa [Nat.mul_div_cancel_left _ (pow_pos (by omega : 0<p) 6)] using valid⟩
    · rintro ⟨bound,div,valid⟩
      refine Finset.mem_image.mpr ⟨x/p^6,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,valid⟩,Nat.mul_div_cancel' div⟩
      exact (Nat.div_lt_iff_lt_mul (pow_pos (by omega) _)).mpr (by simpa [mul_comm] using bound)
  have same : classes p r (b+1) = U ∪ V := by
    ext x
    simp only [classes,Finset.mem_filter,Finset.mem_range,Finset.mem_union,rangeU,rangeV]
    have test : soluble p r (6*b+6) x ↔ (0<x%m ∧ x%m≤r) ∨
        p^6∣x ∧ soluble p r (6*b) (x/p^6) := block_test h hr
    rw [six,test]
    tauto
  have disjoint : Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro x hu hv
    exact (Nat.ne_of_gt (rangeU.mp hu).2.1) (Nat.mod_eq_zero_of_dvd (pars.2.2.trans (rangeV.mp hv).2.1))
  have inj : Set.InjOn f (↑P : Set (ℕ × ℕ)) := by
    rintro ⟨a,c⟩ one ⟨d,e⟩ two eq
    have sc := Finset.mem_Icc.mp (Finset.mem_product.mp one).2
    have se := Finset.mem_Icc.mp (Finset.mem_product.mp two).2
    change m*a+c=m*d+e at eq
    have rem := congrArg (·%m) eq
    simp only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (by omega : c < m),Nat.mod_eq_of_lt (by omega : e < m)] at rem
    refine Prod.ext ?_ rem
    change a=d
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) (by omega)
  rw [same,Finset.card_union_of_disjoint disjoint,show U.card=P.card from Finset.card_image_of_injOn inj,
    show V.card=(classes p r b).card from Finset.card_image_of_injective _ (fun _ _ eq => Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0<p) 6) eq)]
  simp [P,t,Nat.mul_comm,Nat.mul_assoc]

/-- Exact finite count, expressed without division of the resulting cardinality. -/
theorem class_count_exact {p m r : ℕ} (h : ((p,m)=(2,8) ∨ (p,m)=(3,9) ∨ (p,m)=(7,7))) (hr : r ≤ 6) (b : ℕ) :
    let soluble (p r k n : ℕ) : Prop :=
      ∃ xs : List ℕ, xs.length = r ∧ (xs.map (·^6)).sum ≡ n [MOD p^k]
    let classes (p r b : ℕ) : Finset ℕ :=
      (Finset.range (p^(6*b))).filter (soluble p r (6*b))
    (p^6-1)*(classes p r b).card + r*(p^6/m) =
      (p^6-1)+r*(p^6/m)*p^(6*b) := by
  intro soluble classes
  induction b with
  | zero =>
    have eq : classes p r 0={0} := by
      ext x
      simp only [classes,Finset.mem_filter,Finset.mem_range,Nat.mul_zero,pow_zero,Finset.mem_singleton]
      constructor
      · intro h; omega
      · rintro rfl; exact ⟨by decide, List.replicate r 0,by simp,by simp [Nat.ModEq]⟩
    simp [eq]
  | succ b ih =>
    have step_count : (classes p r (b+1)).card = r*(p^6/m)*p^(6*b)+(classes p r b).card := class_count_step h hr b
    rw [step_count,show 6*(b+1)=6*b+6 by omega,pow_add]
    rcases h with e|e|e <;> cases e <;> norm_num1 at ih ⊢ <;> nlinarith only [ih]

/-- Limiting share of all residues that pass the congruence test. -/
theorem residue_proportion {p m r : ℕ} (h : ((p,m)=(2,8) ∨ (p,m)=(3,9) ∨ (p,m)=(7,7))) (hr : r ≤ 6) :
    let soluble (p r k n : ℕ) : Prop :=
      ∃ xs : List ℕ, xs.length = r ∧ (xs.map (·^6)).sum ≡ n [MOD p^k]
    let classes (p r b : ℕ) : Finset ℕ :=
      (Finset.range (p^(6*b))).filter (soluble p r (6*b))
    Tendsto (fun b : ℕ => ((classes p r b).card:ℝ) / (p:ℝ)^(6*b))
      atTop (𝓝 ((r:ℝ)*(p^6/m:ℕ)/((p:ℝ)^6-1))) := by
  intro soluble classes
  have pp : 1<p := by rcases h with e|e|e <;> cases e <;> decide
  let L : ℝ := (r:ℝ)*(p^6/m:ℕ)/((p:ℝ)^6-1)
  have eq (b : ℕ) : ((classes p r b).card:ℝ) / (p:ℝ)^(6*b) =
      L+(1-L)*((1:ℝ)/(p:ℝ)^6)^b := by
    have raw := class_count_exact h hr b
    rw [div_pow,one_pow,←pow_mul]
    dsimp [L]
    have cast := congrArg (fun a : ℕ => (a:ℝ)) raw
    have p1 : 1≤p^6 := one_le_pow₀ pp.le
    push_cast [Nat.cast_sub p1] at cast
    have hp : 0 < (p:ℝ) := by exact_mod_cast (zero_lt_one.trans pp)
    have base : 1 < (p:ℝ)^6 := one_lt_pow₀ (by exact_mod_cast pp) (by decide)
    field_simp [(sub_pos.mpr base).ne',hp.ne']
    linear_combination cast
  have base : 1<(p:ℝ)^6 := one_lt_pow₀ (by exact_mod_cast pp) (by decide)
  have geo := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0:ℝ)≤1/(p:ℝ)^6)
    (by have hp : 0 < (p:ℝ)^6 := by positivity
        apply (div_lt_iff₀ hp).mpr
        simpa only [one_mul] using base)
  simpa only [eq,mul_zero,add_zero] using (tendsto_const_nhds (x:=L)).add (geo.const_mul (1-L))

private theorem combine_lists {a b : ℕ} (cop : a.Coprime b) {xs ys : List ℕ}
    (len : xs.length=ys.length) : ∃ zs : List ℕ, zs.length=xs.length ∧
    (zs.map (·^6)).sum ≡ (xs.map (·^6)).sum [MOD a] ∧
    (zs.map (·^6)).sum ≡ (ys.map (·^6)).sum [MOD b] := by
  induction xs generalizing ys with
  | nil => have e : ys=[] := List.length_eq_zero_iff.mp len.symm; subst ys; exact ⟨[],rfl,.rfl,.rfl⟩
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      obtain ⟨tail,size,ha,hb⟩ := ih (by simpa using len)
      let z := Nat.chineseRemainder cop x y
      exact ⟨z.val::tail,by simpa using size, (z.property.1.pow 6).add ha,(z.property.2.pow 6).add hb⟩

private theorem soluble_mul {p q r k n : ℕ} (cop : p.Coprime q) :
    let soluble (p r k n : ℕ) : Prop :=
      ∃ xs : List ℕ, xs.length = r ∧ (xs.map (·^6)).sum ≡ n [MOD p^k]
    soluble (p*q) r k n ↔ soluble p r k n ∧ soluble q r k n := by
  intro soluble
  have pq := (cop.pow_left k).pow_right k
  constructor
  · rintro ⟨xs,len,eq⟩
    rw [mul_pow] at eq
    obtain ⟨a,b⟩ := (Nat.modEq_and_modEq_iff_modEq_mul pq).mpr eq
    exact ⟨⟨xs,len,a⟩,⟨xs,len,b⟩⟩
  · rintro ⟨⟨xs,a,hx⟩,⟨ys,b,hy⟩⟩
    obtain ⟨zs,len,u,v⟩ := combine_lists pq (a.trans b.symm)
    refine ⟨zs,len.trans a,?_⟩
    rw [mul_pow]
    exact (Nat.modEq_and_modEq_iff_modEq_mul pq).mp ⟨u.trans hx,v.trans hy⟩

/-- A common list of r summands exists modulo each power of 42 exactly
when the three local criteria hold separately. -/
theorem simultaneous_iff {r n : ℕ} (hr : r≤6) :
    let soluble (p r k n : ℕ) : Prop :=
      ∃ xs : List ℕ, xs.length = r ∧ (xs.map (·^6)).sum ≡ n [MOD p^k]
    (∀ k, soluble 42 r k n) ↔ n=0 ∨
      ∀ p m : ℕ, ((p,m)=(2,8) ∨ (p,m)=(3,9) ∨ (p,m)=(7,7)) → ∃ j u : ℕ, n=p^(6*j)*u ∧ 0<u%m ∧ u%m≤r := by
  intro soluble
  have split (k : ℕ) : soluble 42 r k n ↔
      (soluble 2 r k n ∧ soluble 3 r k n) ∧ soluble 7 r k n := by
    have first : soluble 42 r k n ↔ soluble 6 r k n ∧ soluble 7 r k n :=
      soluble_mul (by decide : (6:ℕ).Coprime 7)
    have second : soluble 6 r k n ↔ soluble 2 r k n ∧ soluble 3 r k n :=
      soluble_mul (by decide : (2:ℕ).Coprime 3)
    rw [first,second]
  constructor
  · intro all
    by_cases z : n=0
    · exact Or.inl z
    right
    intro p m h
    apply ((soluble_all_iff h hr).mp ?_).resolve_left z
    intro k
    obtain ⟨⟨a,b⟩,c⟩ := (split k).mp (all k)
    rcases h with e|e|e <;> cases e <;> assumption
  · intro h k
    apply (split k).mpr
    have atp (p m : ℕ) (g : ((p,m)=(2,8) ∨ (p,m)=(3,9) ∨ (p,m)=(7,7))) : soluble p r k n := by
      apply (soluble_all_iff g hr).mpr _ k
      rcases h with e|each
      · exact Or.inl e
      · exact Or.inr (each p m g)
    exact ⟨⟨atp 2 8 (Or.inl rfl),atp 3 9 (Or.inr (Or.inl rfl))⟩,atp 7 7 (Or.inr (Or.inr rfl))⟩

private theorem distinct_lifts (M : ℕ) (pos : 0<M) (xs : List ℕ) :
    ∃ ys : List ℕ, ys.length=xs.length ∧ ys.Nodup ∧ (∀ y∈ys, 0<y) ∧
      (ys.map (·^6)).sum ≡ (xs.map (·^6)).sum [MOD M] := by
  induction xs with
  | nil => exact ⟨[],rfl,List.nodup_nil,by simp,.rfl⟩
  | cons x xs ih =>
    obtain ⟨ys,len,unique,positive,eq⟩ := ih
    let y := x+M*(ys.sum+1)
    have above : ys.sum<y := by
      have e := Nat.mul_le_mul_right (ys.sum+1) pos
      dsimp [y]; omega
    have fresh : y∉ys := fun h => (Nat.not_le_of_lt above) (List.single_le_sum (fun a _ => Nat.zero_le a) _ h)
    have yy : y ≡ x [MOD M] := by simp [y,Nat.ModEq]
    refine ⟨y::ys,by simpa using len,List.nodup_cons.mpr ⟨fresh,unique⟩,?_,(yy.pow 6).add eq⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl|mem
    · omega
    · exact positive _ mem

/-- At each finite modulus the same residue can be witnessed by distinct positive integers. -/
theorem distinct_positive_iff {p r k n : ℕ} (hp : 0<p) :
    let soluble (p r k n : ℕ) : Prop :=
      ∃ xs : List ℕ, xs.length = r ∧ (xs.map (·^6)).sum ≡ n [MOD p^k]
    soluble p r k n ↔ ∃ xs : List ℕ, xs.length=r ∧ xs.Nodup ∧
      (∀ x∈xs, 0<x) ∧ (xs.map (·^6)).sum ≡ n [MOD p^k] := by
  intro soluble
  constructor
  · rintro ⟨xs,len,eq⟩
    obtain ⟨ys,sz,unique,pos,mod⟩ := distinct_lifts (p^k) (pow_pos hp _) xs
    exact ⟨ys,sz.trans len,unique,pos,mod.trans eq⟩
  · rintro ⟨xs,len,_,_,eq⟩; exact ⟨xs,len,eq⟩

private theorem soluble_congr {p r k n u : ℕ} (eq : n ≡ u [MOD p^k]) :
    let soluble (p r k n : ℕ) : Prop :=
      ∃ xs : List ℕ, xs.length = r ∧ (xs.map (·^6)).sum ≡ n [MOD p^k]
    soluble p r k n ↔ soluble p r k u := by
  intro soluble
  constructor
  · rintro ⟨xs,sz,h⟩; exact ⟨xs,sz,h.trans eq⟩
  · rintro ⟨xs,sz,h⟩; exact ⟨xs,sz,h.trans eq.symm⟩

private theorem class_product {p q : ℕ} (pp : 0<p) (qq : 0<q) (cop : p.Coprime q) (r b : ℕ) :
    let soluble (p r k n : ℕ) : Prop :=
      ∃ xs : List ℕ, xs.length = r ∧ (xs.map (·^6)).sum ≡ n [MOD p^k]
    let classes (p r b : ℕ) : Finset ℕ :=
      (Finset.range (p^(6*b))).filter (soluble p r (6*b))
    (classes (p*q) r b).card = (classes p r b).card*(classes q r b).card := by
  intro soluble classes
  classical
  let k := 6*b
  let A := p^k
  let B := q^k
  have ap : 0<A := pow_pos pp _
  have bp : 0<B := pow_pos qq _
  have ab : A.Coprime B := (cop.pow_left k).pow_right k
  rw [←Finset.card_product]
  apply Finset.card_bij (fun x _ => (x%A,x%B))
  · intro x hx
    have valid := (soluble_mul cop).mp (Finset.mem_filter.mp hx).2
    apply Finset.mem_product.mpr
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ ap),
        (soluble_congr (Nat.mod_modEq x A)).mpr valid.1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ bp),
        (soluble_congr (Nat.mod_modEq x B)).mpr valid.2⟩⟩
  · intro x hx y hy eq
    have v : x ≡ y [MOD A*B] := (Nat.modEq_and_modEq_iff_modEq_mul ab).mp
      ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩
    exact v.eq_of_lt_of_lt (by simpa only [A,B,k,←mul_pow] using Finset.mem_range.mp (Finset.mem_filter.mp hx).1)
      (by simpa only [A,B,k,←mul_pow] using Finset.mem_range.mp (Finset.mem_filter.mp hy).1)
  · rintro ⟨x,y⟩ hit
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hit
    obtain ⟨xlt,xv⟩ := Finset.mem_filter.mp hx
    obtain ⟨ylt,yv⟩ := Finset.mem_filter.mp hy
    let z := Nat.chineseRemainder ab x y
    have zlt := Nat.chineseRemainder_lt_mul ab x y ap.ne' bp.ne'
    refine ⟨z.val,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,(soluble_mul cop).mpr
      ⟨(soluble_congr z.property.1).mpr xv,(soluble_congr z.property.2).mpr yv⟩⟩,?_⟩
    · simpa only [mul_pow] using zlt
    · exact Prod.ext ((show z.val%A=x%A from z.property.1).trans (Nat.mod_eq_of_lt (Finset.mem_range.mp xlt)))
        ((show z.val%B=y%B from z.property.2).trans (Nat.mod_eq_of_lt (Finset.mem_range.mp ylt)))

/-- Exact product law for the number of admissible residues of a common sum modulo powers of 42. -/
theorem simultaneous_count (r b : ℕ) :
    let soluble (p r k n : ℕ) : Prop :=
      ∃ xs : List ℕ, xs.length = r ∧ (xs.map (·^6)).sum ≡ n [MOD p^k]
    let classes (p r b : ℕ) : Finset ℕ :=
      (Finset.range (p^(6*b))).filter (soluble p r (6*b))
    (classes 42 r b).card = (classes 2 r b).card*(classes 3 r b).card*(classes 7 r b).card := by
  intro soluble classes
  rw [show 42=2*3*7 by decide,class_product (p:=2*3) (q:=7) (by decide) (by decide) (by decide),
    class_product (p:=2) (q:=3) (by decide) (by decide) (by decide)]

open Filter Topology in
/-- Limiting share of residues admissible simultaneously at 2, 3, and 7. -/
theorem simultaneous_proportion {r : ℕ} (hr : r ≤ 6) :
    let soluble (p r k n : ℕ) : Prop :=
      ∃ xs : List ℕ, xs.length = r ∧ (xs.map (·^6)).sum ≡ n [MOD p^k]
    let classes (p r b : ℕ) : Finset ℕ :=
      (Finset.range (p^(6*b))).filter (soluble p r (6*b))
    Tendsto (fun b : ℕ => ((classes 42 r b).card:ℝ) / 42^(6*b)) atTop
      (𝓝 (343*(r:ℝ)^3/169936)) := by
  intro soluble classes
  rw [show 343*(r:ℝ)^3/169936 = ((r:ℝ)*8/63)*(r*81/728)*(r*16807/117648) by ring]
  have a := residue_proportion (p:=2) (m:=8) (Or.inl rfl) hr
  have b := residue_proportion (p:=3) (m:=9) (Or.inr (Or.inl rfl)) hr
  have c := residue_proportion (p:=7) (m:=7) (Or.inr (Or.inr rfl)) hr
  have t := (a.mul b).mul c
  norm_num1 at t
  convert t using 1
  funext n
  rw [simultaneous_count,show (42:ℝ)=2*3*7 by norm_num,mul_pow,mul_pow]
  push_cast
  ring

open Filter Topology

private theorem residue_frequency {d : ℕ} (hd : 0 < d) (a : ℕ) :
    Tendsto (fun N : ℕ => (N.count (· ≡ a [MOD d]) : ℝ)/N) atTop (𝓝 (1/(d:ℝ))) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))
  filter_upwards [eventually_ge_atTop 1] with N hN
  have Np : (0:ℝ) < N := by exact_mod_cast hN
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  have cnt := Nat.count_modEq_card N hd a
  have lo : N/d ≤ N.count (· ≡ a [MOD d]) := by omega
  have hi : N.count (· ≡ a [MOD d]) ≤ N/d+1 := by split at cnt <;> omega
  have floorL := Nat.div_mul_le_self N d
  have floorU := Nat.mod_add_div N d
  have rem := Nat.mod_lt N hd
  have above : N ≤ (N/d+1)*d := by nlinarith only [floorU,rem]
  have lower : N ≤ N.count (· ≡ a [MOD d])*d+d := by nlinarith only [above,Nat.mul_le_mul_right d lo]
  have upper : N.count (· ≡ a [MOD d])*d ≤ N+d := by nlinarith only [floorL,Nat.mul_le_mul_right d hi]
  have lo' : (N:ℝ) ≤ (N.count (· ≡ a [MOD d]):ℝ)*d+d := by exact_mod_cast lower
  have hi' : (N.count (· ≡ a [MOD d]):ℝ)*d ≤ N+d := by exact_mod_cast upper
  rw [Real.dist_eq,abs_le]
  constructor <;> field_simp [Np.ne',dp.ne'] <;> linarith only [lo',hi']

private theorem classes_frequency {d : ℕ} (hd : 0 < d) (S : Finset ℕ)
    (inside : ∀ a ∈ S, a < d) :
    let proportion (P : ℕ → Prop) [DecidablePred P] (N : ℕ) : ℝ :=
      (((Finset.range N).filter P).card:ℝ)/N
    Tendsto (proportion (fun n => n%d∈S)) atTop (𝓝 ((S.card:ℝ)/d)) := by
  intro proportion
  classical
  have h := tendsto_finsetSum S (fun a ha => residue_frequency hd a)
  have e (N : ℕ) : proportion (fun n => n%d∈S) N = ∑ a∈S, (N.count (· ≡ a [MOD d]):ℝ)/N := by
    rw [←Finset.sum_div,←Nat.cast_sum]
    dsimp only [proportion]
    congr 2
    calc
      _ = ∑ j∈S, ((Finset.range N).filter (fun n => n%d=j)).card :=
        (Finset.sum_card_fiberwise_eq_card_filter (Finset.range N) S (·%d)).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [Nat.count_eq_card_filter_range]
        simp only [Nat.ModEq,Nat.mod_eq_of_lt (inside a ha)]
  rw [show proportion (fun n => n%d∈S) = _ from funext e]
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_one_div] using h

/-- The only residue whose finite test may be inconclusive is zero modulo the full precision. -/
theorem complete_away_from_zero {p m r b n : ℕ} (rule : ((p,m)=(2,8) ∨ (p,m)=(3,9) ∨ (p,m)=(7,7))) (hr : r≤6) :
    let soluble (p r k n : ℕ) : Prop :=
      ∃ xs : List ℕ, xs.length = r ∧ (xs.map (·^6)).sum ≡ n [MOD p^k]
    soluble p r (6*b) n → ¬p^(6*b)∣n → ∀ k, soluble p r k n := by
  intro soluble valid away
  induction b generalizing n with
  | zero => simp at away
  | succ b ih =>
    have test : soluble p r (6*b+6) n ↔ (0<n%m ∧ n%m≤r) ∨ p^6∣n ∧ soluble p r (6*b) (n/p^6) := block_test rule hr
    rw [show 6*(b+1)=6*b+6 by omega,test] at valid
    rcases valid with good|⟨div,down⟩
    · apply (soluble_all_iff rule hr).mpr
      exact Or.inr ⟨0,n,by simp,good⟩
    have hd := Nat.mul_div_cancel' div
    have limited : ¬p^(6*b)∣n/p^6 := by
      intro h
      apply away
      rw [show 6*(b+1)=6+6*b by omega,pow_add,←hd]
      exact Nat.mul_dvd_mul_left _ h
    have all := ih down limited
    intro k
    obtain ⟨xs,sz,eq⟩ := (block_test (k:=k) rule hr).mpr (Or.inr ⟨div,all k⟩)
    exact ⟨xs,sz,eq.of_dvd (pow_dvd_pow p (by omega))⟩

open Classical in
/-- The natural density of integers soluble at every power of the given prime. -/
theorem all_precision_density {p m r : ℕ} (rule : ((p,m)=(2,8) ∨ (p,m)=(3,9) ∨ (p,m)=(7,7))) (hr : r≤6) :
    let soluble (p r k n : ℕ) : Prop :=
      ∃ xs : List ℕ, xs.length = r ∧ (xs.map (·^6)).sum ≡ n [MOD p^k]
    Tendsto (fun N : ℕ => (((Finset.range N).filter (fun n => ∀ k, soluble p r k n)).card:ℝ)/N)
      atTop (𝓝 ((r:ℝ)*(p^6/m:ℕ)/((p:ℝ)^6-1))) := by
  intro soluble
  classical
  let classes (p r b : ℕ) : Finset ℕ :=
    (Finset.range (p^(6*b))).filter (soluble p r (6*b))
  let proportion (P : ℕ → Prop) [DecidablePred P] (N : ℕ) : ℝ :=
    (((Finset.range N).filter P).card:ℝ)/N
  have pp : 1 < p := by rcases rule with e|e|e <;> cases e <;> decide
  let P := fun n => ∀ k, soluble p r k n
  change Tendsto (proportion P) _ _
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  have ep : 0 < ε/5 := by positivity
  have u := residue_proportion rule hr
  have z : Tendsto (fun b : ℕ => 1/(p:ℝ)^(6*b)) atTop (𝓝 0) := by
    have bp : (1:ℝ)<(p:ℝ)^6 := one_lt_pow₀ (by exact_mod_cast pp) (by decide)
    have gz := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0:ℝ)≤1/(p:ℝ)^6)
      (show 1/(p:ℝ)^6<1 by rw [div_lt_iff₀ (by positivity : (0:ℝ)<(p:ℝ)^6)]; simpa)
    simpa only [div_pow,one_pow,←pow_mul] using gz
  obtain ⟨b,ub,zb⟩ := ((Metric.tendsto_nhds.mp u _ ep).and (Metric.tendsto_nhds.mp z _ ep)).exists
  let d := p^(6*b)
  let S := classes p r b
  have hd : 0 < d := pow_pos (by omega) _
  have modded (n : ℕ) : n%d∈S ↔ soluble p r (6*b) n := by
    change n%d ∈ (Finset.range d).filter _ ↔ _
    simp only [Finset.mem_filter,Finset.mem_range,Nat.mod_lt _ hd,true_and]
    constructor <;> rintro ⟨xs,sz,eq⟩
    · exact ⟨xs,sz,eq.trans (Nat.mod_modEq n d)⟩
    · exact ⟨xs,sz,eq.trans (Nat.mod_modEq n d).symm⟩
  have fs : Tendsto (proportion (fun n => n%d∈S)) atTop (𝓝 ((S.card:ℝ)/d)) := classes_frequency hd S (fun a ha => Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
  have zs : Tendsto (proportion (fun n => n%d∈({0}:Finset ℕ))) atTop (𝓝 ((({0}:Finset ℕ).card:ℝ)/d)) := classes_frequency hd {0} (by simpa using hd)
  filter_upwards [Metric.tendsto_nhds.mp fs _ ep,Metric.tendsto_nhds.mp zs _ ep] with N us vs
  have two : proportion P N ≤ proportion (fun n => n%d∈S) N := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro n hn
    obtain ⟨mem,valid⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨mem,(modded n).mpr (valid _)⟩
  have one : proportion (fun n => n%d∈S) N ≤ proportion P N + proportion (fun n => n%d∈({0}:Finset ℕ)) N := by
    simp only [proportion,←add_div,←Nat.cast_add]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
    apply Nat.cast_le.mpr
    rw [Finset.card_filter,Finset.card_filter,Finset.card_filter,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro n hn
    by_cases g : n%d∈S
    · by_cases v : d∣n
      · simp only [Finset.mem_singleton,Nat.mod_eq_zero_of_dvd v,if_true]; split_ifs <;> omega
      · have good : ∀ k, soluble p r k n := complete_away_from_zero rule hr ((modded n).mp g) v
        simp only [if_pos g,if_pos good]; omega
    · simp [g]
  have cast : (d:ℝ)=(p:ℝ)^(6*b) := by simp [d]
  simp only [Real.dist_eq] at ub zb us vs ⊢
  rw [abs_lt] at ub us vs ⊢
  simp only [sub_zero,abs_lt] at zb
  rw [Finset.card_singleton,Nat.cast_one,cast] at vs
  rw [cast] at us
  change - (ε/5) < (S.card:ℝ)/(p:ℝ)^(6*b)-_ ∧ (S.card:ℝ)/(p:ℝ)^(6*b)-_ < ε/5 at ub
  constructor <;> linarith

/-- Natural density of integers that are sums of r sixth powers at every
power of 42. The representing list may vary with the precision. -/
theorem simultaneous_natural_density {r : ℕ} (hr : r ≤ 6) :
    let soluble (p r k n : ℕ) : Prop :=
      ∃ xs : List ℕ, xs.length = r ∧ (xs.map (·^6)).sum ≡ n [MOD p^k]
    Tendsto (fun N : ℕ => (((Finset.range N).filter (fun n => ∀ k, soluble 42 r k n)).card:ℝ)/N)
      atTop (𝓝 (343*(r:ℝ)^3/169936)) := by
  intro soluble
  classical
  let proportion (P : ℕ → Prop) [DecidablePred P] (N : ℕ) : ℝ :=
    (((Finset.range N).filter P).card:ℝ)/N
  let classes (p r b : ℕ) : Finset ℕ :=
    (Finset.range (p^(6*b))).filter (soluble p r (6*b))
  let P := fun n => ∀ k, soluble 42 r k n
  let L := 343*(r:ℝ)^3/169936
  change Tendsto (proportion P) _ (𝓝 L)
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  have ep : 0 < ε/10 := by positivity
  have u : Tendsto (fun b : ℕ => ((classes 42 r b).card:ℝ) / 42^(6*b)) atTop (𝓝 L) :=
    simultaneous_proportion hr
  have z : Tendsto (fun b : ℕ => (1:ℝ)/2^(6*b)) atTop (𝓝 0) := by
    simpa only [div_pow,one_pow,←pow_mul] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1:ℝ)/2^6) (by norm_num : (1:ℝ)/2^6 < 1)
  obtain ⟨b,ub,zb⟩ := ((Metric.tendsto_nhds.mp u _ ep).and (Metric.tendsto_nhds.mp z _ ep)).exists
  let q := fun p : ℕ => p^(6*b)
  let S := classes 42 r b
  let M := fun p n : ℕ => n%(q p)=0
  have dp {p : ℕ} (hp : 0 < p) : 0 < q p := pow_pos hp _
  have modded (n : ℕ) : n%(q 42)∈S ↔ soluble 42 r (6*b) n := by
    change n%(q 42) ∈ (Finset.range (q 42)).filter _ ↔ _
    simp only [Finset.mem_filter,Finset.mem_range,Nat.mod_lt _ (dp (by decide : 0 < 42)),true_and]
    constructor <;> rintro ⟨xs,sz,eq⟩
    · exact ⟨xs,sz,eq.trans (Nat.mod_modEq n _)⟩
    · exact ⟨xs,sz,eq.trans (Nat.mod_modEq n _).symm⟩
  have covered (n : ℕ) (h : n%(q 42)∈S) (h₂ : ¬M 2 n) (h₃ : ¬ M 3 n) (h₇ : ¬M 7 n) : P n := by
    apply (simultaneous_iff hr).mpr
    by_cases hz : n=0
    · exact Or.inl hz
    right
    intro p m rule
    have div : p ∣ 42 := by rcases rule with g|g|g <;> cases g <;> decide
    obtain ⟨xs,l,eq⟩ := (modded n).mp h
    have localValid : soluble p r (6*b) n := ⟨xs,l,eq.of_dvd (pow_dvd_pow_of_dvd div _)⟩
    have away : ¬ q p ∣ n := by
      rcases rule with g|g|g <;> cases g <;> intro hd <;> first
        | exact h₂ (Nat.mod_eq_zero_of_dvd hd)
        | exact h₃ (Nat.mod_eq_zero_of_dvd hd)
        | exact h₇ (Nat.mod_eq_zero_of_dvd hd)
    have all := complete_away_from_zero rule hr localValid away
    exact ((soluble_all_iff rule hr).mp all).resolve_left hz
  have fs : Tendsto (proportion (fun n => n%(q 42)∈S)) atTop (𝓝 ((S.card:ℝ)/(q 42))) :=
    classes_frequency (dp (by decide)) S (fun a ha => Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
  have zeroFrequency (p : ℕ) (pp : 0 < p) : Tendsto (proportion (M p)) atTop (𝓝 (1/(q p:ℝ))) := by
    have h := classes_frequency (dp pp) ({0}:Finset ℕ) (by simpa using dp pp)
    simpa only [Finset.mem_singleton,Finset.card_singleton,Nat.cast_one] using h
  filter_upwards [Metric.tendsto_nhds.mp fs _ ep,Metric.tendsto_nhds.mp (zeroFrequency 2 (by decide)) _ ep,
    Metric.tendsto_nhds.mp (zeroFrequency 3 (by decide)) _ ep,Metric.tendsto_nhds.mp (zeroFrequency 7 (by decide)) _ ep] with N us z₂ z₃ z₇
  have upper : proportion P N ≤ proportion (fun n => n%(q 42)∈S) N := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro n hn
    obtain ⟨mem,valid⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨mem,(modded n).mpr (valid _)⟩
  have lower : proportion (fun n => n%(q 42)∈S) N ≤ proportion P N +
      proportion (M 2) N + proportion (M 3) N + proportion (M 7) N := by
    simp only [proportion,←add_div,←Nat.cast_add]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
    apply Nat.cast_le.mpr
    simp only [Finset.card_filter,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro n _
    have claim := covered n
    change (if n%(q 42)∈S then 1 else 0) ≤ (if P n then 1 else 0)+(if M 2 n then 1 else 0)+
      (if M 3 n then 1 else 0)+(if M 7 n then 1 else 0)
    split_ifs <;> first | decide | omega | simp_all
  have small (p : ℕ) (hp : 2 ≤ p) : 1/(q p:ℝ) ≤ (1:ℝ)/2^(6*b) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.pow_le_pow_left hp (6*b)
  have fb : (↑(q 42):ℝ)=(42:ℝ)^(6*b) := by simp [q]
  simp only [Real.dist_eq,abs_lt] at ub zb us z₂ z₃ z₇ ⊢
  simp only [sub_zero] at zb
  rw [fb] at us
  change - (ε/10) < (S.card:ℝ)/(42:ℝ)^(6*b)-L ∧ (S.card:ℝ)/(42:ℝ)^(6*b)-L < ε/10 at ub
  constructor <;> linarith only [ub.1,ub.2,zb.2,us.1,us.2,z₂.2,z₃.2,z₇.2,
    small 2 (by decide),small 3 (by decide),small 7 (by decide),upper,lower,pos]

end Local

private lemma local_residue (p : ℕ) (hp : p = 2 ∨ p = 3 ∨ p = 7) :
    ∃ m : ℕ, 6 < m ∧ ∀ x : ℕ, x^6 ≡ (if p ∣ x then 0 else 1) [MOD m] := by
  have get (m : ℕ) (rule : (p,m)=(2,8) ∨ (p,m)=(3,9) ∨ (p,m)=(7,7)) :
      6 < m ∧ ∀ x : ℕ, x^6 ≡ (if p ∣ x then 0 else 1) [MOD m] := by
    obtain ⟨_, size, _, law⟩ := Local.parameters rule
    refine ⟨size, fun x => ?_⟩
    by_cases d : p ∣ x <;> simpa [Nat.ModEq, d, Nat.mod_eq_of_lt (by omega : 1 < m)] using law x
  rcases hp with rfl | rfl | rfl
  · exact ⟨8, get 8 (Or.inl rfl)⟩
  · exact ⟨9, get 9 (Or.inr (Or.inl rfl))⟩
  · exact ⟨7, get 7 (Or.inr (Or.inr rfl))⟩

theorem sixth_unit_count {s : Finset ℕ} {N p : ℕ} (hs : s.card = 6)
    (he : ∑ x ∈ s, x^6 = N^6) (hp : p = 2 ∨ p = 3 ∨ p = 7) :
    (s.filter fun x => ¬p ∣ x).card = if p ∣ N then 0 else 1 := by
  obtain ⟨m, hm, hr⟩ := local_residue p hp
  have h := count_mod hr s
  rw [he] at h
  have b := Finset.card_filter_le s (fun x => ¬ p ∣ x)
  exact (h.symm.trans (hr N)).eq_of_lt_of_lt (by omega) (by split <;> omega)

private lemma dilation (p : ℕ) (hp : 0 < p) : Function.Injective (fun x : ℕ => p*x) := by
  intro a b h; exact Nat.eq_of_mul_eq_mul_left hp h

private lemma scale_ways {p N : ℕ} (hp : 0 < p) (s : Finset ℕ) :
    s.image (fun x => p*x) ∈ ((Finset.Icc 1 (p*N)).powersetCard 6).filter (fun a => ∑ x ∈ a, x ^ 6 = (p*N) ^ 6)
      ↔ s ∈ ((Finset.Icc 1 N).powersetCard 6).filter (fun a => ∑ x ∈ a, x ^ 6 = N ^ 6) := by
  rw [mem_ways, mem_ways, Finset.card_image_of_injective _ (dilation p hp),
    Finset.sum_image (fun i _ j _ h => dilation p hp h)]
  simp_rw [mul_pow]
  rw [← Finset.mul_sum]
  have hs : s.image (fun x => p*x) ⊆ Finset.Icc 1 (p*N) ↔ s ⊆ Finset.Icc 1 N := by
    rw [Finset.image_subset_iff]
    change (∀ x ∈ s, p*x ∈ Finset.Icc 1 (p*N)) ↔ (∀ x ∈ s, x ∈ Finset.Icc 1 N)
    simp [Finset.mem_Icc, Nat.one_le_iff_ne_zero, Nat.mul_le_mul_left_iff hp, hp.ne']
  simp [hs, hp.ne']

/-- If each representation has all its bases divisible by p, division by p is onto. -/
private theorem reps_scale_of_common {p N : ℕ} (hpos : 0 < p)
    (all : ∀ s ∈ ((Finset.Icc 1 (p*N)).powersetCard 6).filter
      (fun a => ∑ x ∈ a, x^6 = (p*N)^6), ∀ x ∈ s, p ∣ x) :
    reps (p*N) = reps N := by
  let ways (N : ℕ) := ((Finset.Icc 1 N).powersetCard 6).filter (fun a => ∑ x ∈ a, x ^ 6 = N ^ 6)
  change (ways (p*N)).card = (ways N).card
  have hw : ways (p*N) = (ways N).image (fun s => s.image (fun x => p*x)) := by
    ext s
    constructor
    · intro hs
      have h {x : ℕ} (hx : x ∈ s) := all s hs x hx
      let u := s.image (fun x => x/p)
      have hinv : u.image (fun x => p*x) = s := by
        ext x
        simp only [u, Finset.mem_image]
        constructor
        · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
          rwa [Nat.mul_div_cancel' (h hz)]
        · intro hx
          exact ⟨x/p, ⟨x, hx, rfl⟩, Nat.mul_div_cancel' (h hx)⟩
      exact Finset.mem_image.mpr ⟨u, (scale_ways hpos u).mp (hinv ▸ hs), hinv⟩
    · intro h
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h
      exact (scale_ways hpos u).mpr hu
  rw [hw, Finset.card_image_of_injective _ (Finset.image_injective (dilation p hpos))]

/-- Removing a factor 2, 3, or 7 preserves the exact count. -/
theorem reps_scale (p N : ℕ) (hp : p = 2 ∨ p = 3 ∨ p = 7) :
    reps (p*N) = reps N := by
  apply reps_scale_of_common (by omega)
  intro s hs x hx
  obtain ⟨_, hc, he⟩ := mem_ways.mp hs
  have h := sixth_unit_count hc he hp
  simp only [dvd_mul_right, if_true, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff, not_not] at h
  exact h hx

/-- Scaling the six summands always gives distinct representations of the larger base. -/
theorem reps_dvd_le {d N : ℕ} (hN : 0 < N) (hd : d ∣ N) : reps d ≤ reps N := by
  obtain ⟨p, rfl⟩ := hd
  have hp : 0 < p := Nat.pos_of_mul_pos_left hN
  rw [Nat.mul_comm d p]
  let ways (N : ℕ) := ((Finset.Icc 1 N).powersetCard 6).filter
    (fun a => ∑ x ∈ a, x ^ 6 = N ^ 6)
  change (ways d).card ≤ (ways (p*d)).card
  have inj := Finset.image_injective (dilation p hp)
  rw [← Finset.card_image_of_injective (ways d) inj]
  apply Finset.card_le_card
  intro s hs
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs
  exact (scale_ways hp u).mpr hu

/-- Every positive base has the same representation count as its factor coprime to 42. -/
theorem reps_core (N : ℕ) (hn : 0 < N) :
    ∃ a b c u : ℕ, N = 2^a*3^b*7^c*u ∧ u.Coprime 42 ∧ reps N = reps u := by
  induction N using Nat.strong_induction_on with
  | h n ih =>
    have divide (p : ℕ) (hp : p = 2 ∨ p = 3 ∨ p = 7) (hd : p ∣ n) :
        ∃ a b c u : ℕ, n = 2^a*3^b*7^c*u ∧ u.Coprime 42 ∧ reps n = reps u := by
      obtain ⟨m, rfl⟩ := hd
      have hm : 0 < m := Nat.pos_of_mul_pos_left hn
      have hlt : m < p*m := by
        calc m = 1*m := by simp
             _ < p*m := Nat.mul_lt_mul_of_pos_right (by omega) hm
      obtain ⟨a,b,c,u,e,hu,hr⟩ := ih m hlt hm
      have eq := (reps_scale p m hp).trans hr
      rcases hp with rfl | rfl | rfl
      · exact ⟨a+1,b,c,u, by rw [e, pow_succ]; ring, hu, eq⟩
      · exact ⟨a,b+1,c,u, by rw [e, pow_succ]; ring, hu, eq⟩
      · exact ⟨a,b,c+1,u, by rw [e, pow_succ]; ring, hu, eq⟩
    by_cases h2 : 2 ∣ n
    · exact divide 2 (Or.inl rfl) h2
    by_cases h3 : 3 ∣ n
    · exact divide 3 (Or.inr (Or.inl rfl)) h3
    by_cases h7 : 7 ∣ n
    · exact divide 7 (Or.inr (Or.inr rfl)) h7
    refine ⟨0,0,0,n,by simp, ?_,rfl⟩
    rw [show 42 = 2*3*7 by decide, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
    exact ⟨⟨(Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm,
      ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr h3).symm⟩,
      ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr h7).symm⟩

private theorem residue13 (x : ℕ) :
    x^6 % 13 = 0 ∧ 13 ∣ x ∨ x^6 % 13 = 1 ∧ ¬13 ∣ x ∨ x^6 % 13 = 12 ∧ ¬13 ∣ x := by
  have small : ∀ a : Fin 13, a.val^6 % 13 = 0 ∧ a.val = 0 ∨
      a.val^6 % 13 = 1 ∧ a.val ≠ 0 ∨ a.val^6 % 13 = 12 ∧ a.val ≠ 0 := by decide
  simpa only [Nat.pow_mod, Nat.mod_mod, Nat.dvd_iff_mod_eq_zero] using small ⟨x%13, by omega⟩

/-- The number of bases divisible by 13 is odd exactly when N is a unit modulo 13. -/
theorem thirteen_parity {N : ℕ} {s : Finset ℕ} (hs : s.card = 6)
    (he : ∑ x ∈ s, x^6 = N^6) :
    (s.filter fun x => 13 ∣ x).card % 2 = if 13 ∣ N then 0 else 1 := by
  let f (x : ℕ) := if 13 ∣ x then 1 else if x^6 % 13 = 1 then 2 else 0
  have step (x : ℕ) : x^6+1 ≡ f x [MOD 13] := by
    rcases residue13 x with ⟨hr,hd⟩|⟨hr,hd⟩|⟨hr,hd⟩ <;>
      simp [Nat.ModEq, f, hd, Nat.add_mod, hr]
  have evenStep (x : ℕ) : f x ≡ (if 13 ∣ x then 1 else 0) [MOD 2] := by
    by_cases hd : 13 ∣ x <;> by_cases hu : x^6 % 13 = 1 <;> simp [Nat.ModEq,f,hd,hu]
  have sum_mod (t : Finset ℕ) : (∑ x ∈ t, (x^6+1)) ≡ (∑ x ∈ t, f x) [MOD 13] ∧
      (∑ x ∈ t, f x) ≡ (t.filter fun x => 13 ∣ x).card [MOD 2] := by
    induction t using Finset.induction_on with
    | empty => exact ⟨rfl,rfl⟩
    | @insert a t ha ih =>
      simp only [Finset.sum_insert ha, Finset.filter_insert]
      refine ⟨(step a).add ih.1, ?_⟩
      by_cases hd : 13 ∣ a <;> simpa [hd, ha, Finset.mem_filter, add_comm] using (evenStep a).add ih.2
  have e := (sum_mod s).1
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, he, hs] at e
  have cap : ∑ x ∈ s, f x ≤ 12 := by
    calc
      _ ≤ ∑ _x ∈ s, 2 := Finset.sum_le_sum fun x _ => by
        dsimp [f]; split <;> (try split) <;> omega
      _ = 12 := by simp [hs]
  have even := (sum_mod s).2
  change _ % 13 = _ % 13 at e
  change _ % 2 = _ % 2 at even
  rcases residue13 N with ⟨hr,hd⟩|⟨hr,hd⟩|⟨hr,hd⟩ <;>
    rw [Nat.add_mod, hr] at e <;> simp [hd] <;> omega

/-- Pearson's six distinct summands give at least one representation.
Source: John Pearson, Zenodo record 24809896 (December 2026). -/
theorem pearson_representation : 0 < reps 32673727 := by
  apply Finset.card_pos.mpr
  let s : Finset ℕ := {10874440,14329791,16860816,17333484,21743400,31884216}
  refine ⟨s, mem_ways.mpr ⟨?_, ?_, ?_⟩⟩
  · dsimp only [s]
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_Icc]
    decide
  · decide
  · decide

/-- The least common denominator of the normalized summands of all representations
divides N and preserves the exact number of representations. -/
theorem denominator_lcm (N : ℕ) (hN : 0 < N) :
    let W := ((Finset.Icc 1 N).powersetCard 6).filter (fun s => ∑ x ∈ s, x^6 = N^6)
    let L := W.lcm (fun s => s.lcm (fun x => N / N.gcd x))
    L ∣ N ∧ reps L = reps N := by
  dsimp only
  let W := ((Finset.Icc 1 N).powersetCard 6).filter (fun s => ∑ x ∈ s, x^6 = N^6)
  let L := W.lcm (fun s => s.lcm (fun x => N / N.gcd x))
  have hL : L ∣ N := Finset.lcm_dvd (fun s _ => Finset.lcm_dvd fun x _ =>
    Nat.div_dvd_of_dvd (Nat.gcd_dvd_left N x))
  have hpL : 0 < L := Nat.pos_of_dvd_of_pos hL hN
  let p := N / L
  have eq : p*L = N := Nat.div_mul_cancel hL
  have hp : 0 < p := by
    apply Nat.pos_of_mul_pos_right (eq ▸ hN)
  refine ⟨hL, ?_⟩
  change reps L = reps N
  rw [←eq]
  apply (reps_scale_of_common hp ?_).symm
  intro s hs x hx
  rw [eq] at hs
  have dsum : N / N.gcd x ∣ s.lcm (fun y => N / N.gcd y) :=
    Finset.dvd_lcm (f := fun y => N / N.gcd y) hx
  have drep : s.lcm (fun y => N / N.gcd y) ∣ L :=
    Finset.dvd_lcm (f := fun t : Finset ℕ => t.lcm (fun y => N / N.gcd y)) (show s ∈ W from hs)
  have dx := dsum.trans drep
  have gn := Nat.gcd_dvd_left N x
  have gp := Nat.pos_of_dvd_of_pos gn hN
  have d1 := (Nat.div_dvd_iff_dvd_mul gn gp).mp dx
  have d2 : p ∣ N.gcd x := by
    apply (Nat.div_dvd_iff_dvd_mul hL hpL).mpr
    simpa [Nat.mul_comm] using d1
  exact d2.trans (Nat.gcd_dvd_right N x)

/-- In particular, any minimum for a prescribed representation count is the LCM of
the denominators of its representations, each already in lowest terms. -/
theorem lcm_of_least {c N : ℕ} (hN : 0 < N) (least : IsLeast {m : ℕ | reps m = c} N) :
    let W := ((Finset.Icc 1 N).powersetCard 6).filter (fun s => ∑ x ∈ s, x^6 = N^6)
    W.lcm (fun s => s.lcm (fun x => N / N.gcd x)) = N := by
  dsimp only
  obtain ⟨hd, he⟩ := denominator_lcm N hN
  exact Nat.le_antisymm (Nat.le_of_dvd hN hd) (least.2 (he.trans least.1))

/-- The LCM attached to one representation is its base after dividing by the
common factor of the base and its summands. -/
theorem primitive_base (N : ℕ) (hN : 0 < N) (s : Finset ℕ) :
    s.lcm (fun x => N / N.gcd x) = N / N.gcd (s.gcd id) := by
  induction s using Finset.induction_on with
  | empty => simp [Nat.div_self hN]
  | @insert x s hx ih =>
    rw [Finset.lcm_insert, Finset.gcd_insert, ih]
    change (N / N.gcd x).lcm (N / N.gcd (s.gcd id)) = N / N.gcd (x.gcd (s.gcd id))
    rw [Nat.div_lcm_eq_div_gcd (Nat.gcd_dvd_left N x) (Nat.gcd_dvd_left N _)]
    simp [Nat.gcd_left_comm, Nat.gcd_comm]

/-- The least base with exactly six representations is the LCM of their six
primitive bases. -/
theorem six_primitive_bases {N : ℕ} (hN : 0 < N) (least : IsLeast {m : ℕ | reps m = 6} N) :
    let W := ((Finset.Icc 1 N).powersetCard 6).filter (fun s => ∑ x ∈ s, x^6 = N^6)
    W.card = 6 ∧ W.lcm (fun s => N / N.gcd (s.gcd id)) = N := by
  dsimp only
  refine ⟨least.1, ?_⟩
  simpa only [primitive_base N hN] using lcm_of_least hN least

private theorem gcd_scale (p : ℕ) (s : Finset ℕ) :
    (s.image (fun x => p*x)).gcd id = p * s.gcd id := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s _ ih =>
    rw [Finset.image_insert, Finset.gcd_insert, ih, Finset.gcd_insert]
    exact Nat.gcd_mul_left p x (s.gcd id)

private theorem primitive_fiber (p n : ℕ) (hp : 0 < p) :
    let W (N : ℕ) := ((Finset.Icc 1 N).powersetCard 6).filter
      (fun u => ∑ x ∈ u, x ^ 6 = N ^ 6)
    ((W (p*n)).filter (fun s => (p*n).gcd (s.gcd id) = p)) =
      ((W n).filter (fun s => n.gcd (s.gcd id) = 1)).image
        (fun s => s.image (fun x => p*x)) := by
  dsimp only
  ext s
  constructor
  · intro hs
    obtain ⟨hrep, hcommon⟩ := Finset.mem_filter.mp hs
    have all {x : ℕ} (hx : x ∈ s) : p ∣ x := by
      have h := Nat.gcd_dvd_right (p*n) (s.gcd id)
      rw [hcommon] at h
      exact h.trans (Finset.gcd_dvd (f := id) hx)
    let u := s.image (fun x => x/p)
    have hinv : u.image (fun x => p*x) = s := by
      ext x
      simp only [u, Finset.mem_image]
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
        rwa [Nat.mul_div_cancel' (all hz)]
      · intro hx
        exact ⟨x/p, ⟨x,hx,rfl⟩, Nat.mul_div_cancel' (all hx)⟩
    have h := gcd_scale p u
    rw [hinv] at h
    rw [h, Nat.gcd_mul_left] at hcommon
    have h1 : n.gcd (u.gcd id) = 1 :=
      Nat.eq_of_mul_eq_mul_left hp (by simpa using hcommon)
    exact Finset.mem_image.mpr ⟨u,
      Finset.mem_filter.mpr ⟨(scale_ways hp u).mp (hinv ▸ hrep), h1⟩, hinv⟩
  · intro hs
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hrep, hgcd⟩ := Finset.mem_filter.mp hu
    refine Finset.mem_filter.mpr ⟨(scale_ways hp u).mpr hrep, ?_⟩
    rw [gcd_scale, Nat.gcd_mul_left, hgcd, mul_one]

/-- Each representation has a unique primitive representation at a divisor of N. -/
theorem reps_primitive_divisor_sum (N : ℕ) (hN : 0 < N) :
    let W (n : ℕ) := ((Finset.Icc 1 n).powersetCard 6).filter
      (fun s => ∑ x ∈ s, x^6 = n^6)
    reps N = ∑ d ∈ N.divisors, ((W d).filter (fun s => d.gcd (s.gcd id) = 1)).card := by
  let W (n : ℕ) := ((Finset.Icc 1 n).powersetCard 6).filter
    (fun s => ∑ x ∈ s, x^6 = n^6)
  let prim (d : ℕ) := ((W d).filter (fun s => d.gcd (s.gcd id) = 1)).card
  change (W N).card = ∑ d ∈ N.divisors, prim d
  have maps : (W N : Set (Finset ℕ)).MapsTo (fun s => N.gcd (s.gcd id)) (↑N.divisors) :=
    fun s _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, hN.ne'⟩
  rw [Finset.card_eq_sum_card_fiberwise maps, ← Nat.sum_div_divisors N prim]
  apply Finset.sum_congr rfl
  intro p hpd
  obtain ⟨hpN,_⟩ := Nat.mem_divisors.mp hpd
  have hp := Nat.pos_of_dvd_of_pos hpN hN
  have e : p*(N/p) = N := Nat.mul_div_cancel' hpN
  have hf := primitive_fiber p (N/p) hp
  dsimp only at hf
  rw [e] at hf
  change ((W N).filter (fun s => N.gcd (s.gcd id) = p)) =
    (((W (N/p)).filter (fun s => (N/p).gcd (s.gcd id) = 1)).image
      (fun s => s.image (fun x => p*x))) at hf
  rw [hf, Finset.card_image_of_injective _ (Finset.image_injective (dilation p hp))]

/-- The least base with exactly six representations has a coprime core equal to
itself. Every proper divisor has at most five representations. -/
theorem least_counterexample (h : ∃ N : ℕ, reps N = 6) :
    ∃ N : ℕ, 0 < N ∧ N.Coprime 42 ∧ reps N = 6 ∧
      ∀ d : ℕ, d ∣ N → d < N → reps d ≤ 5 := by
  classical
  let N := Nat.find h
  have he : reps N = 6 := Nat.find_spec h
  have hn : 0 < N := by
    by_contra! hN
    have hz := OMA.R_oeis_a350430_R1.reps_eq_zero_of_lt N (by omega)
    omega
  obtain ⟨a,b,c,u,e,hu,hr⟩ := reps_core N hn
  have hud : u ∣ N := ⟨2^a*3^b*7^c, by rw [e, Nat.mul_comm u]⟩
  have hle := Nat.le_of_dvd hn hud
  have hge : N ≤ u := Nat.find_min' h (hr.symm.trans he)
  have hnu := Nat.le_antisymm hge hle
  refine ⟨N, hn, hnu ▸ hu, he, ?_⟩
  intro d hd hlt
  have hbound := reps_dvd_le hn hd
  have hne : reps d ≠ 6 := Nat.find_min h hlt
  omega

private lemma strict_base {s : Finset ℕ} {N : ℕ} (hs : s ⊆ Finset.Icc 1 N)
    (hc : s.card = 6) (he : ∑ t ∈ s, t^6 = N^6) (x : ℕ) (hx : x ∈ s) : x < N := by
  have hxn := (Finset.mem_Icc.mp (hs hx)).2
  obtain ⟨y, hy, hne⟩ := s.exists_mem_ne (by omega) x
  have hypos := (Finset.mem_Icc.mp (hs hy)).1
  have hy' := Finset.single_le_sum (f := fun t : ℕ => t^6) (fun _ _ => Nat.zero_le _)
    (Finset.mem_erase.mpr ⟨hne,hy⟩)
  have hsum := Finset.sum_erase_add s (fun t : ℕ => t^6) hx
  have hy6 : 0 < y^6 := pow_pos hypos 6
  by_contra! h
  obtain rfl : x = N := by omega
  omega

/-- All other sixth powers contribute multiples of the full sixth power of p. -/
theorem unit_lift {n p x : ℕ} {s : Finset ℕ} (sum : ∑ t ∈ s, t^6 = n^6)
    (one : (s.filter fun t => ¬p∣t).card = 1) (mem : x ∈ s) (unit : ¬p∣x) :
    x^6 ≡ n^6 [MOD p^6] := by
  have hx : x ∈ s.filter (fun t => ¬p∣t) := Finset.mem_filter.mpr ⟨mem, unit⟩
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp one
  have ex : x = v := Finset.mem_singleton.mp (hv ▸ hx)
  have div : p^6 ∣ ∑ t ∈ s.erase x, t^6 := by
    apply Finset.dvd_sum
    intro t ht
    apply pow_dvd_pow_of_dvd
    by_contra h
    have hit : t ∈ s.filter (fun a => ¬p∣a) := Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp ht).2, h⟩
    have et : t = v := Finset.mem_singleton.mp (hv ▸ hit)
    exact (Finset.mem_erase.mp ht).1 (et.trans ex.symm)
  have z := Nat.modEq_zero_iff_dvd.mpr div
  have h := (z.add_right (x ^ 6)).symm
  rwa [Nat.zero_add, Finset.sum_erase_add _ _ mem, sum] at h


set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
/-- No base coprime to 42 below 1837 can carry a six-term representation. -/
theorem finite_cutoff {s : Finset ℕ} {n : ℕ}
    (sum : ∑ t ∈ s, t^6 = n^6) (lt : ∀ t∈s, t<n)
    (hn2 : ¬2∣n) (hn3 : ¬3∣n) (hn7 : ¬7∣n)
    (units : ∀ p : ℕ, p=2 ∨ p=3 ∨ p=7 → (s.filter fun t => ¬p∣t).card=1) :
    1837 ≤ n := by
  let sixthKey (x : ℕ) := x^6 % 117649
  let buckets : Std.TreeMap ℕ (List ℕ) :=
    (List.range 1837).foldl (fun acc x => acc.insert (sixthKey x) (x :: acc.getD (sixthKey x) [])) {}


  let eligible (n x : ℕ) : Bool :=
    (x % 2 == 0 || x^6 % 64 == n^6 % 64) &&
    (x % 3 == 0 || x^6 % 729 == n^6 % 729) &&
    (x % 7 == 0 || x^6 % 117649 == n^6 % 117649)

  let hasUnit (n p : ℕ) (xs : List ℕ) : Bool :=
    xs.any fun x => x<n && x % p != 0 && eligible n x

  let blocked (n : ℕ) : Bool :=
    n % 2 == 0 || n % 3 == 0 || n % 7 == 0 ||
    !hasUnit n 7 (buckets.getD (sixthKey n) []) || !hasUnit n 3 (List.range n) || !hasUnit n 2 (List.range n)
  have valid_eligible {x : ℕ} (mem : x ∈ s) : eligible n x := by
    have lift (p : ℕ) (hp : p=2 ∨ p=3 ∨ p=7) :
        x%p=0 ∨ x^6 % (p^6) = n^6 % (p^6) := by
      by_cases h : p ∣ x
      · exact Or.inl (Nat.mod_eq_zero_of_dvd h)
      · exact Or.inr (unit_lift sum (units p hp) mem h)
    simp only [eligible, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    exact ⟨⟨lift 2 (by decide), lift 3 (by decide)⟩, lift 7 (by decide)⟩
  have indexed : (List.range 1837).all
      (fun x => (buckets.getD (sixthKey x) []).contains x) := by
    dsimp only [buckets, sixthKey]
    decide +kernel

  have table : (List.range 1837).all blocked := by
    dsimp only [blocked, hasUnit, eligible, buckets, sixthKey]
    decide +kernel
  by_contra! small
  have b := List.all_eq_true.mp table n (List.mem_range.mpr small)
  have witnesses (p : ℕ) (hp : p=2 ∨ p=3 ∨ p=7) :
      hasUnit n p (if p=7 then buckets.getD (sixthKey n) [] else List.range n) := by
    have many := units p hp
    have pos : 0 < (s.filter fun t => ¬p∣t).card := by omega
    obtain ⟨t, inFilter⟩ := Finset.card_pos.mp pos
    obtain ⟨mem, nu⟩ := Finset.mem_filter.mp inFilter
    have tl := lt t mem
    apply List.any_eq_true.mpr
    refine ⟨t, ?_, ?_⟩
    · split
      next e =>
        subst p
        have div := unit_lift sum many mem nu
        have same : sixthKey t = sixthKey n := div
        rw [←same]
        exact List.contains_iff_mem.mp (List.all_eq_true.mp indexed t (List.mem_range.mpr (tl.trans small)))
      next => exact List.mem_range.mpr tl
    · simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
      exact ⟨⟨tl, fun e => nu (Nat.dvd_of_mod_eq_zero e)⟩, valid_eligible mem⟩
  have w2 := witnesses 2 (by decide)
  have w3 := witnesses 3 (by decide)
  have w7 := witnesses 7 (by decide)
  change hasUnit n 2 (List.range n) = true at w2
  change hasUnit n 3 (List.range n) = true at w3
  change hasUnit n 7 (buckets.getD (sixthKey n) []) = true at w7
  have h2 : n % 2 ≠ 0 := fun e => hn2 (Nat.dvd_of_mod_eq_zero e)
  have h3 : n % 3 ≠ 0 := fun e => hn3 (Nat.dvd_of_mod_eq_zero e)
  have h7 : n % 7 ≠ 0 := fun e => hn7 (Nat.dvd_of_mod_eq_zero e)
  simp [blocked, h2, h3, h7, w2, w3, w7] at b

open Std in
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
/-- The three exceptional terms may coincide. All remaining terms are multiples
of 42, and their rescaled sixth powers are checked by matching pair sums. -/
theorem joint_cutoff {s : Finset ℕ} {n : ℕ}
    (bounds : ∀ x∈s, 0 < x ∧ x < n) (hc : s.card=6)
    (sum : ∑ x ∈ s,x^6=n^6) (hn2 : ¬2∣n) (hn3 : ¬3∣n) (hn7 : ¬7∣n)
    (units : ∀ p : ℕ, p=2 ∨ p=3 ∨ p=7 → (s.filter fun x => ¬p∣x).card=1) :
    4097 ≤ n := by
  by_contra! small
  let roots (p k : ℕ) : List ℕ :=
    Nat.rec [0] (fun i prev => prev.flatMap fun r =>
      ((List.range p).map fun j => r + p^i*j).filter fun a => a^6%(p^(i+1)) == 1%(p^(i+1))) k

  let choicesRaw (n p : ℕ) : List ℕ :=
    let m := p^6
    (roots p 6).flatMap fun w =>
      (List.range (4096/m+1)).map fun j => n*w%m+m*j

  let eligible (n x : ℕ) : Bool :=
    (x%2 == 0 || x^6%64 == n^6%64) &&
    (x%3 == 0 || x^6%729 == n^6%729) &&
    (x%7 == 0 || x^6%117649 == n^6%117649)

  let choices (n p : ℕ) : List ℕ :=
    (choicesRaw n p).filter fun x => 0<x && x<n && x%p != 0 && eligible n x

  let pairSums : TreeSet ℕ := TreeSet.ofList
    ((List.range 98).flatMap fun a => (List.range 98).map fun b => a^6+b^6)

  let fits (k r : ℕ) : Bool :=
    match k with
    | 0 => r == 0
    | 1 => (List.range 98).any fun a => a^6 == r
    | t+2 => Nat.rec (fun x => pairSums.contains x) (fun _ prev x =>
        (List.range 98).any fun a => a^6≤x && prev (x-a^6)) t r

  let candidate (n a b c : ℕ) : Bool :=
    let e : Finset ℕ := {a,b,c}
    let k := 6-e.card
    let u := ∑ x ∈ e, x^6
    let r := (n^6-u)/42^6
    (e.filter (fun t => ¬2∣t)).card == 1 &&
      (e.filter (fun t => ¬3∣t)).card == 1 &&
      (e.filter (fun t => ¬7∣t)).card == 1 &&
      u ≤ n^6 && (n^6-u)%42^6 == 0 &&
      r%7 ≤ k && r%8 ≤ k && r%9 ≤ k &&
      fits k r

  let ruledOut (n : ℕ) : Bool :=
    n%2 == 0 || n%3 == 0 || n%7 == 0 ||
    !( (choices n 7).any fun a => (choices n 3).any fun b =>
      (choices n 2).any fun c => candidate n a b c )

  have roots_cover {p : ℕ} (hp : 0 < p) (k x : ℕ)
      (h : x^6 ≡ 1 [MOD p^k]) : x%(p^k) ∈ roots p k := by
    induction k with
    | zero => simp [roots,Nat.mod_one]
    | succ k ih =>
      let v := x%(p^(k+1))
      have vp : v < p^(k+1) := Nat.mod_lt _ (by positivity)
      have hd : p^k ∣ p^(k+1) := pow_dvd_pow _ (by omega)
      have u : v%(p^k) ∈ roots p k := by
        change x%(p^(k+1))%(p^k) ∈ _
        rw [Nat.mod_mod_of_dvd x hd]
        exact ih (h.of_dvd hd)
      have j : v/p^k < p := (Nat.div_lt_iff_lt_mul (pow_pos hp _)).mpr (by rwa [Nat.mul_comm,←pow_succ])
      change v ∈ List.flatMap _ (roots p k)
      apply List.mem_flatMap.mpr
      refine ⟨_,u,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,List.mem_range.mpr j,Nat.mod_add_div v _⟩,?_⟩⟩
      exact beq_iff_eq.mpr (((Nat.mod_modEq x _).pow 6).trans h)

  have raw_cover {n x p : ℕ} (px : x < 4097) (hp : p.Prime) (hn : ¬p∣n)
      (e : x^6 ≡ n^6 [MOD p^6]) : x ∈ choicesRaw n p := by
    let m := p^6
    have cp : n.Coprime m := ((hp.coprime_iff_not_dvd.mpr hn).symm).pow_right _
    have hm : 1 < m := one_lt_pow₀ hp.one_lt (by decide)
    obtain ⟨inv,_,hei⟩ := Nat.exists_mul_mod_eq_one_of_coprime cp hm
    have hi : n*inv ≡ 1 [MOD m] := by simpa [Nat.ModEq, Nat.mod_eq_of_lt hm] using hei
    let w := (x*inv)%m
    have hroot : w^6 ≡ 1 [MOD m] := calc
      w^6 ≡ (x*inv)^6 [MOD m] := (Nat.mod_modEq _ _).pow 6
      _ = x^6*inv^6 := by ring
      _ ≡ n^6*inv^6 [MOD m] := e.mul_right _
      _ = (n*inv)^6 := by ring
      _ ≡ 1 [MOD m] := by simpa using hi.pow 6
    have wr : w∈roots p 6 := by
      have h := roots_cover hp.pos 6 w hroot
      have hw : w < p^6 := Nat.mod_lt _ (by omega)
      rwa [Nat.mod_eq_of_lt hw] at h
    have hx : n*w ≡ x [MOD m] := calc
      n*w ≡ n*(x*inv) [MOD m] := (Nat.mod_modEq _ _).mul_left _
      _ = x*(n*inv) := by ring
      _ ≡ x*1 [MOD m] := hi.mul_left _
      _ = x := by simp
    apply List.mem_flatMap.mpr
    refine ⟨w,wr,List.mem_map.mpr ⟨x/m,List.mem_range.mpr (by
      change x/m < 4096/m+1
      have : x / m ≤ 4096 / m := Nat.div_le_div_right (show x≤4096 by omega)
      omega),?_⟩⟩
    change n*w%m+m*(x/m)=x
    rw [show n*w%m=x%m from hx,Nat.mod_add_div]

  have fits_add {k a r : ℕ} (ha : a < 98) (ht : fits k r) :
      fits (k+1) (a^6+r) := by
    match k with
    | 0 =>
      have eq : r=0 := by simpa [fits] using ht
      subst r
      simp only [fits, Nat.add_zero, List.any_eq_true, beq_iff_eq]
      exact ⟨a,List.mem_range.mpr ha,rfl⟩
    | 1 =>
      have h : ∃ b ∈ List.range 98, b^6=r := by simpa [fits] using ht
      obtain ⟨b,hb,rfl⟩ := h
      simp only [fits,pairSums,TreeSet.contains_ofList,List.contains_iff_mem,List.mem_flatMap,
        List.mem_map]
      exact ⟨a,List.mem_range.mpr ha,b,hb,rfl⟩
    | k+2 =>
      apply List.any_eq_true.mpr
      refine ⟨a,List.mem_range.mpr ha,?_⟩
      simp
      exact ht

  have fits_sum (s : Finset ℕ) (f : ℕ → ℕ) (h : ∀ x ∈ s, f x < 98) :
      fits s.card (∑ x ∈ s, (f x)^6) := by
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert x s hx ih =>
      rw [Finset.card_insert_of_notMem hx,Finset.sum_insert hx]
      exact fits_add (h x (Finset.mem_insert_self ..)) (ih (fun t ht => h t (Finset.mem_insert_of_mem ht)))

  have sum_mod_small (s : Finset ℕ) (f : ℕ → ℕ) (m : ℕ) (hm : 0 < m)
      (h : ∀ v : Fin m, v.val^6 % m ≤ 1) : (∑ x ∈ s,(f x)^6) % m ≤ s.card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      rw [Finset.sum_insert hx,Finset.card_insert_of_notMem hx,Nat.add_mod]
      have v := h ⟨(f x)%m,Nat.mod_lt _ (by omega)⟩
      have e : ((f x)%m)^6 % m = (f x)^6 % m := (Nat.mod_modEq _ _).pow 6
      change ((f x)%m)^6 % m ≤ 1 at v
      rw [e] at v
      exact (Nat.mod_le _ _).trans (by omega)


  have numeric : (List.range 4097).all ruledOut := by
    dsimp only [ruledOut,choices,choicesRaw,roots,eligible,candidate,fits,pairSums]
    decide +kernel
  have ht := List.all_eq_true.mp numeric n (List.mem_range.mpr small)
  have isEligible {v : ℕ} (hv : v∈s) : eligible n v := by
    have l (p : ℕ) (hp : p=2 ∨ p=3 ∨ p=7) :
        v%p=0 ∨ v^6%(p^6)=n^6%(p^6) := by
      by_cases h : p ∣ v
      · exact Or.inl (Nat.mod_eq_zero_of_dvd h)
      · exact Or.inr (unit_lift sum (units p hp) hv h)
    simp only [eligible,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq]
    exact ⟨⟨l 2 (by decide),l 3 (by decide)⟩,l 7 (by decide)⟩
  have one (p : ℕ) (hp : p=2 ∨ p=3 ∨ p=7) :
      ∃ x∈s, ¬p∣x ∧ x∈choices n p ∧ ∀ t∈s, ¬p∣t → t=x := by
    obtain ⟨x,hx⟩ := Finset.card_eq_one.mp (units p hp)
    have hit : x∈s.filter (fun t => ¬p∣t) := hx ▸ Finset.mem_singleton_self x
    obtain ⟨mem,unit⟩ := Finset.mem_filter.mp hit
    obtain ⟨pos,lt⟩ := bounds x mem
    refine ⟨x,mem,unit,?_,fun t ht hu => Finset.mem_singleton.mp (hx ▸ Finset.mem_filter.mpr ⟨ht,hu⟩)⟩
    apply List.mem_filter.mpr
    have e : x^6%(p^6)=n^6%(p^6) := unit_lift sum (units p hp) mem unit
    have pp : p.Prime := by rcases hp with h|h|h <;> subst p <;> decide
    have pn : ¬p∣n := by rcases hp with h|h|h <;> subst p <;> assumption
    refine ⟨raw_cover (lt.trans small) pp pn e,?_⟩
    simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne]
    exact ⟨⟨⟨pos,lt⟩,fun hz => unit (Nat.dvd_of_mod_eq_zero hz)⟩,isEligible mem⟩
  obtain ⟨a,ma,ua,ca,uniq7⟩ := one 7 (by decide)
  obtain ⟨b,mb,ub,cb,uniq3⟩ := one 3 (by decide)
  obtain ⟨c,mc,uc,cc,uniq2⟩ := one 2 (by decide)
  let e : Finset ℕ := {a,b,c}
  let rest := s \ e
  let r := ∑ x ∈ rest,(x/42)^6
  let u := ∑ x ∈ e,x^6
  have sub : e ⊆ s := by simp [e,Finset.insert_subset_iff,ma,mb,mc]
  have uniq {p w : ℕ} (hw : w∈e) (notdiv : ¬p∣w)
      (unique : ∀ t∈s, ¬p∣t → t=w) : (e.filter fun t => ¬p∣t).card=1 := by
    apply Finset.card_eq_one.mpr
    refine ⟨w,Finset.ext (fun t => ?_)⟩
    simp only [Finset.mem_filter,Finset.mem_singleton]
    exact ⟨fun ⟨he,nu⟩ => unique t (sub he) nu,fun h => h ▸ ⟨hw,notdiv⟩⟩
  have u2 := uniq (w:=c) (by simp [e]) uc uniq2
  have u3 := uniq (w:=b) (by simp [e]) ub uniq3
  have u7 := uniq (w:=a) (by simp [e]) ua uniq7
  have allDiv (x) (hx : x∈rest) : 42∣x := by
    obtain ⟨hs,he⟩ := Finset.mem_sdiff.mp hx
    have ne : x≠a ∧ x≠b ∧ x≠c := by simpa [e] using he
    have d2 : 2∣x := by by_contra h; exact ne.2.2 (uniq2 x hs h)
    have d3 : 3∣x := by by_contra h; exact ne.2.1 (uniq3 x hs h)
    have d7 : 7∣x := by by_contra h; exact ne.1 (uniq7 x hs h)
    omega
  have scaled : 42^6*r = ∑ x ∈ rest,x^6 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [← Nat.mul_pow, Nat.mul_div_cancel' (allDiv x hx)]
  have total : 42^6*r+u = n^6 := by
    rw [scaled]
    exact (Finset.sum_sdiff sub).trans sum
  have number : rest.card = 6-e.card := by
    change (s \ e).card = _
    rw [Finset.card_sdiff_of_subset sub,hc]
  have diff : n^6-u = 42^6*r := by omega
  have mod0 : (n^6-u)%42^6=0 := by rw [diff]; simp
  have quo : (n^6-u)/42^6=r := by rw [diff]; exact Nat.mul_div_cancel_left _ (by decide)
  have guard (m : ℕ) (hm : 0 < m) (test : ∀ v : Fin m, v.val^6%m ≤ 1) :
      r % m ≤ 6 - e.card := number ▸ sum_mod_small rest (fun x => x/42) m hm test
  have test := fits_sum rest (fun x => x/42) (fun x hx => by
    have lt := (bounds x (Finset.mem_sdiff.mp hx).1).2
    omega)
  have accept : candidate n a b c := by
    change (((((((((e.filter _).card==1 && (e.filter _).card==1) && (e.filter _).card==1) &&
      decide (u≤n^6)) && ((n^6-u)%42^6==0)) && decide (((n^6-u)/42^6)%7≤6-e.card)) &&
      decide (((n^6-u)/42^6)%8≤6-e.card)) && decide (((n^6-u)/42^6)%9≤6-e.card)) &&
      fits (6-e.card) ((n^6-u)/42^6)) = true
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,quo]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨u2,u3⟩,u7⟩,by omega⟩,mod0⟩,guard 7 (by decide) (by decide)⟩,
      guard 8 (by decide) (by decide)⟩,guard 9 (by decide) (by decide)⟩,number ▸ test⟩
  have hit : ((choices n 7).any fun a => (choices n 3).any fun b =>
      (choices n 2).any fun c => candidate n a b c) :=
    List.any_eq_true.mpr ⟨a,ca,List.any_eq_true.mpr ⟨b,cb,List.any_eq_true.mpr ⟨c,cc,accept⟩⟩⟩
  have h2 : n%2 ≠ 0 := fun h => hn2 (Nat.dvd_of_mod_eq_zero h)
  have h3 : n%3 ≠ 0 := fun h => hn3 (Nat.dvd_of_mod_eq_zero h)
  have h7 : n%7 ≠ 0 := fun h => hn7 (Nat.dvd_of_mod_eq_zero h)
  simp [ruledOut,hit,h2,h3,h7] at ht

/-- A represented 42-coprime base must meet the simultaneous local tests. -/
theorem lower_bound_of_rep {N : ℕ} (hcop : N.Coprime 42) (h : 0 < reps N) :
    4097 ≤ N := by
  obtain ⟨s, hs⟩ := Finset.card_pos.mp h
  obtain ⟨hsub, hc, he⟩ := mem_ways.mp hs
  have c := hcop
  rw [show 42 = 2*3*7 by decide, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right] at c
  have h2 := Nat.prime_two.coprime_iff_not_dvd.mp c.1.1.symm
  have h3 := (by decide : Nat.Prime 3).coprime_iff_not_dvd.mp c.1.2.symm
  have h7 := (by decide : Nat.Prime 7).coprime_iff_not_dvd.mp c.2.symm
  apply joint_cutoff (fun t ht => ⟨(Finset.mem_Icc.mp (hsub ht)).1, strict_base hsub hc he t ht⟩) hc he h2 h3 h7
  intro p hp
  have hnd : ¬ p ∣ N := by rcases hp with rfl|rfl|rfl <;> assumption
  simpa [hnd] using sixth_unit_count hc he hp

/-- All powers of 2, 3 and 7 times a positive coprime core below the cutoff
have zero representations. -/
theorem small_core_zero (a b c u : ℕ) (hcop : u.Coprime 42) (hu : u < 4097) :
    reps (2^a*3^b*7^c*u) = 0 := by
  have H (p k m : ℕ) (hp : p = 2 ∨ p = 3 ∨ p = 7) : reps (p^k*m) = reps m := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Nat.mul_assoc, reps_scale p _ hp, ih]
  rw [Nat.mul_assoc, Nat.mul_assoc, H 2 _ _ (by decide), H 3 _ _ (by decide),
    H 7 _ _ (by decide)]
  by_contra! h
  have := lower_bound_of_rep hcop (by omega : 0 < reps u)
  omega

/-- At a first represented base under divisibility, only primitive solutions count. -/
def H1 : Prop := ∀ N : ℕ, 4097 ≤ N → N.Coprime 42 →
  (∀ d : ℕ, d ∣ N → d < N → reps d = 0) →
  let W := ((Finset.Icc 1 N).powersetCard 6).filter (fun s => ∑ x ∈ s, x^6 = N^6)
  (W.filter (fun s => N.gcd (s.gcd id) = 1)).card ≠ 6

/-- With inherited representations, the primitive counts over divisors must
avoid six at a least counterexample whose primitive bases have LCM equal to N. -/
def H2 : Prop := ∀ N : ℕ, 4097 ≤ N → N.Coprime 42 →
  (∀ d : ℕ, d ∣ N → d < N → reps d ≤ 5) →
  (∃ d : ℕ, d ∣ N ∧ d < N ∧ 0 < reps d) →
  let W (d : ℕ) := ((Finset.Icc 1 d).powersetCard 6).filter (fun s => ∑ x ∈ s, x^6 = d^6)
  (W N).lcm (fun s => N / N.gcd (s.gcd id)) = N →
  (∑ d ∈ N.divisors, ((W d).filter (fun s => d.gcd (s.gcd id) = 1)).card) ≠ 6

theorem main : H1 → H2 → OMA.R_oeis_a350430_R1.H2 := by
  intro h1 h2 N _ he
  obtain ⟨n, hpos, hn, eq, hsmall⟩ := least_counterexample ⟨N, he⟩
  have hi := lower_bound_of_rep hn (by omega : 0 < reps n)
  let W (d : ℕ) := ((Finset.Icc 1 d).powersetCard 6).filter (fun s => ∑ x ∈ s, x^6 = d^6)
  let prim (d : ℕ) := ((W d).filter (fun s => d.gcd (s.gcd id) = 1)).card
  have total : (∑ d ∈ n.divisors, prim d) = 6 :=
    (reps_primitive_divisor_sum n hpos).symm.trans eq
  by_cases hd : ∃ d : ℕ, d ∣ n ∧ d < n ∧ 0 < reps d
  · let L := (W n).lcm (fun s => n / n.gcd (s.gcd id))
    have ⟨hdiv, hcount⟩ : L ∣ n ∧ reps L = reps n := by
      simpa only [primitive_base n hpos] using denominator_lcm n hpos
    have hL : L = n := by
      have hle := Nat.le_of_dvd hpos hdiv
      by_contra! hh
      have := hsmall L hdiv (by omega)
      omega
    exact h2 n hi hn hsmall hd hL total
  · have zero (d : ℕ) (hv : d ∣ n) (hlt : d < n) : reps d = 0 := by
      by_contra! h
      exact hd ⟨d, hv, hlt, by omega⟩
    have only : (∑ d ∈ n.divisors, prim d) = prim n := by
      apply Finset.sum_eq_single n
      · intro d hd' hdn
        obtain ⟨hv,_⟩ := Nat.mem_divisors.mp hd'
        have hz := zero d hv (_root_.lt_of_le_of_ne (Nat.le_of_dvd hpos hv) hdn)
        have hle : prim d ≤ reps d := Finset.card_filter_le _ _
        omega
      · intro h
        exact (h (Nat.mem_divisors.mpr ⟨dvd_rfl, hpos.ne'⟩)).elim
    exact h1 n hi hn zero (only.symm.trans total)

end OMA.R_oeis_a350430_R1_H2_R1
